#!/usr/bin/env python3
"""Step CA30M: large pages at a desk of many saved searches, without the old search, compiled (doc/trace/CA30M.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30m/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30m/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

One command is modelled as in ca29k/run.py, from which the callers, the words and the builds are taken too. What is new is modelled here:
a page that isn't sent leaves its search to be replayed, if that many were free, and otherwise the old search is kept or the page declined.

1. Random callers with several searches, all pairs of stores, rooms from none to more than enough, and credits around what a replay needs:
   the client prints what is expected, for both ways to deal with a lack of credit. So does CA29K's desk, asked beside it by the same
   program. A desk that lends what a replay needs replays more than the credit.
2. Two searches are saved whenever the room or the commands end, and opened again by a new process, until both are over: all answers come,
   each once, also after pages that were withheld or declined.
3. No proof is compiled into the client.
4. Live data stays small for a page that is sent and for one that isn't, but not at CA29K's desk, nor if the old search is kept.
5. GHC counts, in a build without its optimiser, the transitions of the walks and of both stores' searches: they are the two sums that are
   printed.
6. Time, allocation and live data beside CA29K's desk. No threshold.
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
from dataclasses import dataclass, field, replace
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca29k", HERE / "ca29k" / "run.py")
assert spec and spec.loader
k = importlib.util.module_from_spec(spec)
sys.modules["ca29k"] = k
spec.loader.exec_module(k)          # the desk that keeps the old search
b, i, v, m = k.b, k.i, k.v, k.m
Open, Tell, Text, Close, Limits, Word = k.Open, k.Tell, k.Text, k.Close, k.Limits, k.Word
PAIRS: Final = k.PAIRS
KEEPING, DECLINING, BEFORE = ("b", "s"), ("d", "e"), ("o", "p")          # bare, and for people
LENDING: Final = "l"
HUGE: Final = k.HUGE


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30m: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Told(k.Told):
    back: int = 0                                               # withheld pages whose search has to be replayed
    kept: int = 0                                               # withheld pages whose old search was kept
    declined: int = 0                                           # pages that weren't made
    places: list[tuple[int, ...]] = field(default_factory=list)


def expected(way: tuple[str, str], limits: "k.Limits", commands: list["i.Command"]) -> Told:         # type: ignore[name-defined]
    if way == BEFORE:
        return k.expected(limits, commands)
    told, desk, room = Told(), k.Desk(limits.credit, limits.allowance, limits.symbols, limits.slots), limits.room
    if room < max(len(k.NO_MORE), len(k.FULL)):
        if room >= len(k.NOTICE):
            told.say(k.WITHHELD)
        return told
    why = None
    for at, c in enumerate(commands):
        if at == limits.most:
            why = Word("out of commands", k.NO_MORE)
            break
        if room < len(k.NOTICE) + k.owed(desk):
            why = Word("out of room", k.FULL)
            break
        paged = isinstance(c, Tell) and c.event[0] == "p"
        old = desk.find(c.place) if isinstance(c, Tell) else None
        page_of = old if paged and old and not old.missing and not old.refused else None
        covered = page_of is not None and page_of.number <= desk.free
        if page_of and not covered and way == DECLINING:
            s = k.Served(Word(f"declined {page_of.number} {desk.free}", k.written(7, page_of.number, desk.free)), desk)
            told.declined += 1
        else:
            s = k.one(c, desk)
        fits = room >= len(s.word.frame) + k.owed(s.desk)
        word = s.word if fits else k.WITHHELD
        told.say(word, s.replayed, s.new, s.read)
        told.requests += s.requests
        room -= len(word.frame)
        before = [(name, x.number) for name, x in desk.table]
        if fits or not (isinstance(c, Open) or paged):
            desk = s.desk
        else:
            told.lost, told.undone = told.lost + s.new, told.undone + isinstance(c, Open)
            desk = replace(desk, left=desk.left - s.new, symbols=desk.symbols - s.read)
            if page_of and covered:
                told.back += 1
                desk = replace(desk.put(c.place, replace(page_of, missing=page_of.number)), free=desk.free - page_of.number)
            elif page_of and s.requests:
                told.kept += 1
            if [(name, x.number) for name, x in desk.table] != before:
                fail("the model moves a search whose page wasn't sent")
        if desk.free + sum(s.aside for _, s in desk.table) + told.replayed != limits.credit or min(desk.free, desk.left, desk.symbols) < 0:
            fail("the model's accounts don't add up")
    if why:
        told.say(why)
        for name, s in reversed(desk.table):
            due = s.missing > 0 and not s.refused
            then, cost = k.replay(s, s.missing) if due else (s, 0)
            told.requests += due
            told.late += cost
            told.ends.append((then, k.last_frame(name, then).frame))
            told.say(k.last_frame(name, then), cost)
    if told.replayed > limits.credit or told.new > limits.allowance or told.read > limits.symbols or len(told.output) > limits.room or len(told.lines) > limits.most + 1 + limits.slots:
        fail("the model exceeds a limit")
    return told


# 1 ------------------------------------------------------------------------------------------------------------------------------

CALLERS: Final = 400


def goes_on(rng: random.Random, commands: list["i.Command"]) -> list["i.Command"]:     # type: ignore[name-defined]
    """After some pages the search is replayed, in case they weren't sent, and asked again."""
    return [x for c in commands for x in ((c, Tell(c.place, "w9999"), c) if isinstance(c, Tell) and c.event[0] == "p" and rng.randrange(3) == 0 else (c,))]


def lends(rng: random.Random, searches: list["i.Search"], pair: tuple[str, str]) -> tuple["k.Limits", list["i.Command"]]:     # type: ignore[name-defined]
    """Two searches come to their numbers, a page of the first isn't sent, and the second moves and is replayed."""
    two = [rng.choice([of for of in searches if len(of.made) > 9]) for _ in range(2)]
    numbers = [rng.randrange(1, len(of.made)) for of in two]
    before = [c for n, (of, at, store) in enumerate(zip(two, numbers, pair, strict=True)) for c in (Open(of, of.text(at), store=store), Tell(n, "w9999"))]
    after = [Tell(1, "l"), Tell(1, "w9999"), Text(0)]
    credit = sum(numbers) + max(numbers) + rng.randrange(min(numbers))
    room = len(k.expected(Limits(most=6), [*before, *after]).output) + rng.randrange(4)
    return Limits(credit, room=room, most=7), [*before, Tell(0, "p9999,9999"), *after]


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(30)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    work, lent = list[tuple[str, str, int | None]](), list[tuple[str, int]]()
    seen = dict.fromkeys(("replayed since", "kept", "declined", "replayed at the end", "the last command", "said otherwise than by CA29K", "the same as by CA29K"), 0)
    for n in range(CALLERS):
        limits, commands = lends(rng, searches, PAIRS[n % 4])
        if (told := expected(KEEPING, limits, commands)).back:
            work.append((k.request(KEEPING[1], limits, commands), told.people, None))
            lent.append((k.request(LENDING, limits, commands), limits.credit))
        commands = goes_on(rng, k.busy(rng, searches, PAIRS[n % 4]))
        free = k.expected(Limits(), commands)
        opened = sum(int(line.split()[2]) for line in free.lines if line.startswith("opened"))
        for credit in (HUGE, opened + rng.randrange(60), opened + rng.randrange(400)):
            limits = Limits(credit, rng.choice((HUGE, rng.randrange(free.new + 1))), most=rng.choice((99, rng.randrange(len(commands) + 1))), slots=rng.choice((99, 2)))
            need = len(expected(BEFORE, limits, commands).output)
            for room in {rng.randrange(need + 1), rng.randrange(need // 2, need + 1), max(need - 1, 0), need}:
                full = replace(limits, room=room)
                old = expected(BEFORE, full, commands)
                work.append((k.request(BEFORE[1], full, commands), old.people, None))
                for way in (KEEPING, DECLINING):
                    told = expected(way, full, commands)
                    work += [(k.request(way[1], full, commands), told.people, None), (k.request(way[0], full, commands), told.output, room)]
                    for what, now in (("replayed since", told.back > 0 and told.replayed > told.late), ("kept", told.kept > 0), ("declined", told.declined > 0),
                                      ("replayed at the end", told.back > 0 and told.late > 0),
                                      ("the last command", told.back > 0 and len(commands) > limits.most > 0 and told.lines[limits.most - 1:limits.most][:1] != [] and told.lines[limits.most - 1].startswith("withheld")),
                                      ("said otherwise than by CA29K", told.output != old.output), ("the same as by CA29K", told.output == old.output and told.lost > 0)):
                        seen[what] += now

    def compare(item: tuple[str, str, int | None]) -> None:
        asked, want, room = item
        if (got := v.ran(program, [asked])) != want:
            fail(f"{asked}: prints {got!r}; expected {want!r}")
        if room is not None and len(got) > room:
            fail(f"{asked}: prints {len(got)} symbols")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
        over = sum(pool.map(lambda item: sum(int(line.split(" | ")[-3]) for line in v.ran(program, [item[0]]).splitlines()) > item[1], lent))
    if min(seen.values()) < 50 or over < 50:
        fail(f"the callers hardly reach some case: {seen}, {over} of {len(lent)}")
    print(f"callers: {len(work)} runs printed what is expected, of {CALLERS} callers, and none of the bare ones more than its room")
    print(f"runs with a page that wasn't sent, by what became of it, and beside CA29K's desk: {seen}")
    print(f"the wrong desk, which lends what a replay needs, replayed more than the credit in {over} of {len(lent)} runs")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def slices(program: Path, saved: Path, print_: int) -> None:
    rng, runs, notices, declined, chains = random.Random(31), 0, 0, 0, 0
    for way, query, other, pair in product((KEEPING, DECLINING), i.QUERIES, i.QUERIES[2:], PAIRS):
        two = [i.search(saved, print_, query, 0), i.search(saved, print_, other, 3)]
        texts, answers, over = [of.text(0) for of in two], [list[str](), list[str]()], [False, False]
        for _ in range(10 ** 4):
            commands: list[i.Command] = [Open(of, text, store=store) for of, text, store in zip(two, texts, pair, strict=True)]     # type: ignore[name-defined]
            commands += [Tell(n, "w9999") for n in (0, 1)]
            for _ in range(rng.randrange(1, 8)):
                commands += [Tell(n := rng.randrange(2), f"p{rng.randrange(1, 6)},{rng.choice((1, 7, 30, 9999))}"), Tell(n, "w9999")]
            commands.append(Text(0))
            room = 75 + sum(map(len, texts)) + rng.randrange(50)
            opened = sum(max(int(o[2]), 0) for o in k.heard(v.ran(program, [k.request(way[0], Limits(), commands[:2])])) if o[0] == "14")
            shown = v.ran(program, [k.request(way[0], Limits(opened + rng.randrange(5 * opened + 1), room=room, most=len(commands) - 1), commands)])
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
            if [(frame[0], frame[1]) for frame in frames[end + 1:]] != [("21", "1"), ("21", "0")]:
                fail(f"the last frames aren't those of both searches: {shown!r}")
            texts = [frame[2] for frame in reversed(frames[end + 1:])]
            if all(over):
                break
        if answers != [[a for made in of.made for a in made] for of in two]:
            fail(f"slices give other answers: {answers}")
        chains += 1
    if min(notices, declined) < 100:
        fail(f"little was withheld or declined: {notices}, {declined}")
    print(f"slices: {runs} runs, each from the last frames of the one before, gave all answers of both searches in {chains} pairs, each once; {notices} notices were sent, and {declined} pages declined")


# 5 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    two = lambda p: [Open(of, of.text(40), store=p[0]), Open(of, of.text(60), store=p[1]), Tell(0, "w99"), Tell(1, "w99")]            # noqa: E731
    last = sum(len(k.last_frame(1, k.Session(of, n, 0)).frame) for n in (40, 60))
    start = len(k.written(14, 0, 40, 14, 1, 60, 3, 3))
    tight = start + last + len(k.FULL) + 10
    page, again = Tell(0, "p99,40"), Tell(0, "w99")
    loads: list[tuple[str, Limits, Callable[[tuple[str, str]], list["i.Command"]]]] = [                            # type: ignore[name-defined]
        ("a page of 40 that is sent", Limits(140, 40, HUGE, slots=2, most=5), lambda p: [*two(p), page, Text(0)]),
        ("one that isn't, and no more commands", Limits(140, 40, tight, slots=2, most=5), lambda p: [*two(p), page, Text(0)]),
        ("the same with one credit less", Limits(139, 40, tight, slots=2, most=5), lambda p: [*two(p), page, Text(0)]),
        ("one that isn't, a replay, and a page of 1", Limits(180, 41, tight, slots=2, most=7), lambda p: [*two(p), page, again, Tell(0, "p1,1"), Text(0)]),
        ("one that isn't, and a move of the other", Limits(200, 40, tight, slots=2, most=6), lambda p: [*two(p), page, Tell(1, p[0]), Text(0)])]
    print("what is done | desk | credit | symbols sent | made again | of them at the end | new | of them withheld | transitions that GHC counted")
    for (what, limits, doings), (desk, way) in product(loads, (("CA29K", BEFORE), ("keeps if short", KEEPING), ("declines if short", DECLINING))):
        results = set()
        for pair in PAIRS:
            commands = doings(pair)
            want = expected(way, limits, commands)
            text, entries = b.profiled(program, k.request(way[0], limits, commands))
            made = entries - want.requests
            results.add((len(want.output), want.replayed, want.late, want.new, want.lost, made))
            if text != want.output or made != want.replayed + want.new:
                fail(f"{what}, {pair}: {made} transitions, {text[-300:]!r}; expected {want}")
        if len(results) != 1:
            fail(f"{what}: the stores differ: {results}")
        print(" | ".join(map(str, (what, desk, limits.credit, *results.pop()))))


# 4 and 6 ------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = b.FREQUENT                        # every collection sees all live data; not timed
QUERY: Final = k.QUERY
DESKS: Final = {"CA29K": BEFORE, "keeps if short": KEEPING, "declines if short": DECLINING}


@dataclass(frozen=True)
class Load:
    limits: Limits
    commands: list["i.Command"]     # type: ignore[name-defined]
    large: tuple[str, ...]          # the desks that keep the old search while a large page is made


def loads(number: int, text: str, store: str, of: "i.Search") -> dict[str, Load]:      # type: ignore[name-defined]
    open_, there, big, much = Open(of, text, store=store), Tell(0, f"w{number}"), Tell(0, "p99999,50000"), 10 ** 7
    tight = len(k.written(14, 0, number, 3)) + 10 * len(k.NOTICE) + len(k.written(21, 0, len(text))) + len(text)
    five = [c for n in range(5) for c in (open_, Tell(n, f"w{number}"))]
    old, short = ("CA29K",), ("CA29K", "keeps if short")
    return {"a page of 1,000": Load(Limits(2 * number, HUGE, much, much, 1), [open_, there, Tell(0, "p99999,1000"), Text(0)], ()),
            "a page of 50,000": Load(Limits(2 * number, HUGE, much, much, 1), [open_, there, big, Text(0)], old),
            "a page of 50,000, not sent, and the end": Load(Limits(2 * number, HUGE, tight, much, 1, 3), [open_, there, big, Text(0)], old),
            "the same with one credit less": Load(Limits(2 * number - 1, HUGE, tight, much, 1, 3), [open_, there, big, Text(0)], short),
            "a page of 50,000, not sent, a replay, and a page of 1": Load(Limits(3 * number, HUGE, tight, much, 1), [open_, there, big, there, Tell(0, "p1,1"), Text(0)], old),
            "5,000 pages of 1": Load(Limits(2 * number + 5000, HUGE, much, much, 1), [open_, there] + [Tell(0, "p1,1")] * 5000, ()),
            "five open, and 5,000 pages of 1": Load(Limits(6 * number + 5000, HUGE, much, much, 5), five + [Tell(n % 5, "p1,1") for n in range(5000)], ()),
            "five open, and a page of 50,000": Load(Limits(6 * number, HUGE, much, much, 5), [*five, big, Text(0)], old)}


def memory(program: Path, saved: Path, print_: int) -> None:
    number = k.q.number_of(saved, "p8,999999")
    of = i.Search(QUERY, 0, print_, ())                         # the model isn't run here
    small, large = list[float](), list[float]()
    for store, (desk, way) in product("lc", DESKS.items()):
        for what, load in loads(number, of.text(number), store, of).items():
            live = m.sampled(program, k.request(way[0], load.limits, load.commands), FREQUENT).live
            (large if desk in load.large else small).append(live)
            if live < 50 if desk in load.large else live > 10:
                fail(f"{what}, {store}, {desk}: {live} MB are live")
    print(f"memory: with a number of {number}, at most {max(small):.1f} MB are live, sent or not, and at least {min(large):.0f} MB where the old search is kept")


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    number = k.q.number_of(saved, "p8,999999")
    of = i.Search(QUERY, 0, print_, ())
    asked: dict[tuple[str, str, str], str] = {}
    for store, name in (("l", "lists"), ("c", "compressed")):
        for what, load in loads(number, of.text(number), store, of).items():
            for desk, way in DESKS.items():
                asked[name, what, desk] = k.request(way[0], load.limits, load.commands)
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
        if output != outputs[name, what, "CA29K"] and "one credit less" not in what:
            fail(f"{name}, {what}: the desks print different things")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "stores | what is done | desk | median ms (least to most) | allocated MB | most live MB | symbols sent"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {len(outputs[key])}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "what is done", "desk", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA30M/Right", "CA30M/Controls", *k.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca30m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca30m", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        slices(program, saved, print_)
        callers(program, saved, print_)
        memory(program, saved, print_)
        counts(b.build(root, "ca30m", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
