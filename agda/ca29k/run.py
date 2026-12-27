#!/usr/bin/env python3
"""Step CA29K: many saved searches with one bound on all that is sent, compiled (doc/trace/CA29K.md). Run by hand; the study's check
covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29k/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29k/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, and the callers are made as in ca25i/run.py. The model below
serves one command as a function from a desk to a desk, writes each word itself, and has the room around it. With much room it is
compared with CA27Q's model, which is another one.

1. Random callers with several searches, all pairs of stores, and rooms from none to more than enough: the client prints what is expected,
   once for people and once as the bare output, whose length is then counted.
2. With much room the bare output is that of CA27Q's desk. The desks that are wrong on purpose send more than the room, or try more than
   the allowance.
3. A second reader, which knows only the commands, takes the bare output apart. Two searches are saved whenever the room or the commands
   end, and opened again from their last frames by a new process, until both are over: all answers come, each once.
4. No proof is compiled into the client.
5. GHC counts, in a build without its optimiser, the transitions of the walks and of both stores' searches: they are the two sums that are
   printed, withheld pages and the replays at the end included. A replay keeps no old session, and a page only while it is made.
6. Time, allocation and live data beside CA27Q's desk, which writes its words in the same way. No threshold.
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
spec = importlib.util.spec_from_file_location("ca27q", HERE / "ca27q" / "run.py")
assert spec and spec.loader
q = importlib.util.module_from_spec(spec)
sys.modules["ca27q"] = q
spec.loader.exec_module(q)          # the model without a room
b, i, v, m = q.b, q.i, q.v, q.m     # builds and GHC's counts, commands and callers, Saved's second implementation, CA21A's samples
Open, Tell, Text, Close = i.Open, i.Tell, i.Text, i.Close
PAIRS: Final = i.PAIRS
BARE, PEOPLE, FIRST_COME, AS_IT_WAS, REFUNDING, REFUNDING_PEOPLE, BEFORE = "bscwrpo"
HUGE: Final = q.HUGE
REASONS: Final = ("too long", "malformed", "other format", "damaged", "other counting", "other program", "other query", "other first limit")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29k: {message}")


def written(*numbers: int | str) -> str:
    return "".join(f"{n}." for n in numbers)


NOTICE, FULL, NO_MORE = written(8), written(20), written(19)


@dataclass(frozen=True)
class Limits:
    credit: int = HUGE
    allowance: int = HUGE
    room: int = HUGE
    symbols: int = HUGE
    slots: int = 99
    most: int = 10 ** 6

    def words(self) -> str:
        return " ".join(map(str, (self.credit, self.allowance, self.room, self.symbols, self.slots, self.most)))


def request(way: str, limits: Limits, commands: list["i.Command"]) -> str:      # type: ignore[name-defined]
    return " ".join((way, limits.words(), *(c.word() for c in commands)))


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Session:
    of: "i.Search"              # type: ignore[name-defined]
    number: int
    missing: int
    refused: bool = False

    @property
    def aside(self) -> int:
        return 0 if self.refused else self.missing

    def text(self) -> str:
        return self.of.text(self.number)


@dataclass(frozen=True)
class Desk:
    free: int
    left: int
    symbols: int
    slots: int
    names: int = 0
    table: tuple[tuple[int, Session], ...] = ()         # the oldest first

    def find(self, name: int) -> Session | None:
        return dict(self.table).get(name)

    def put(self, name: int, s: Session) -> "Desk":
        return replace(self, table=tuple((n, s if n == name else old) for n, old in self.table))


@dataclass(frozen=True)
class Word:
    shown: str
    frame: str


@dataclass(frozen=True)
class Served:
    word: Word
    desk: Desk
    replayed: int = 0
    new: int = 0
    read: int = 0
    requests: int = 0


def last_frame(name: int, s: Session) -> Word:
    if s.refused:
        return Word(f"end {name} wrong number", written(22, name))
    return Word(f"end {name} {s.text()}", written(21, name, len(s.text())) + s.text())


def owed(desk: Desk) -> int:
    return max(len(NO_MORE), len(FULL)) + sum(max(len(last_frame(n, replace(s, refused=r)).frame) for r in (False, True)) for n, s in desk.table)


def replay(s: Session, allowed: int) -> tuple[Session, int]:
    end, reached = len(s.of.made), s.number - s.missing
    cost = min(allowed, s.missing, end - reached)
    return replace(s, missing=s.missing - cost, refused=s.missing > cost and reached + cost == end), cost


def standing(s: Session) -> Word:
    if s.refused:
        return Word("no such number", written(6))
    return Word(f"suspended {s.missing}", written(4, s.missing)) if s.missing else Word("there", written(3))


def opening(c: "Open", desk: Desk) -> Served:           # type: ignore[valid-type]
    if len(desk.table) == desk.slots:
        return Served(Word("no slot", written(12)), desk)
    limit = min(c.limit, desk.symbols)
    read = min(len(c.text), limit)
    then = replace(desk, symbols=desk.symbols - read)
    if len(c.text) > limit:
        return Served(Word("out of input", written(11)) if desk.symbols < c.limit else Word("too long", written(9, 0)), then, read=read)
    judged = v.judged(c.of.print_, c.of.query, c.limit, c.first, c.text)
    if not judged.startswith("admitted"):
        return Served(Word(judged, written(9, REASONS.index(judged))), then, read=read)
    first, number = map(int, judged.split()[1:])
    if first != c.of.first:
        fail("the model has the transitions of another first limit")
    if number > desk.free:
        return Served(Word(f"unfunded {number} {desk.free}", written(13, number, desk.free)), then, read=read)
    name, s = desk.names, Session(c.of, number, number)
    return Served(Word(f"opened {name} {number}", written(14, name, number)), replace(then, free=desk.free - number, names=name + 1, table=(*desk.table, (name, s))), read=read)


def page(name: int, s: Session, wanted: int, quota: int, desk: Desk) -> Served:
    answers, at, end = list[str](), s.number, len(s.of.made)
    while len(answers) < wanted and at - s.number < min(quota, desk.left) and at < end:
        answers += s.of.made[at]
        at += 1
    new, short = at - s.number, quota > desk.left and len(answers) < wanted and at < end
    line = ("out of pages " if short else "") + "".join(f"{a} " for a in answers) + f"| {at} {'cut' if at < end else 'exhausted'}"
    frame = written(2, at, 2 if short else 0 if at < end else 1, len(answers), *(n for a in answers for n in a.split(",")))
    return Served(Word(line, frame), replace(desk.put(name, replace(s, number=at)), left=desk.left - new), new=new, requests=1)


def one(c: "i.Command", desk: Desk) -> Served:          # type: ignore[name-defined]
    if isinstance(c, Open):
        return opening(c, desk)
    if (s := desk.find(c.place)) is None:
        return Served(Word("nobody", written(18)), desk)
    if isinstance(c, Close):
        return Served(Word("closed", written(17)), replace(desk, free=desk.free + s.aside, table=tuple(x for x in desk.table if x[0] != c.place)))
    if isinstance(c, Text):
        return Served(Word("no text", written(16)) if s.missing else Word(s.text(), written(15, len(s.text())) + s.text()), desk)
    if s.refused:
        return Served(standing(s), desk)
    if c.event[0] == "p" and not s.missing:
        return page(c.place, s, *map(int, c.event[1:].split(",")), desk)
    if c.event[0] == "w" and s.missing:
        then, cost = replay(s, int(c.event[1:]))
        return Served(standing(then), replace(desk.put(c.place, then), free=desk.free + s.aside - cost - then.aside), cost, requests=1)
    if c.event in ("l", "c"):
        have = desk.free + s.aside
        if s.missing <= have < s.number:
            return Served(Word(f"declined {s.number} {have}", written(7, s.number, have)), desk)
        then = replace(s, missing=s.number)
        return Served(standing(then), replace(desk.put(c.place, then), free=have - s.number))
    return Served(standing(s), desk)


@dataclass
class Told:
    lines: list[str] = field(default_factory=list)
    output: str = ""
    replayed: int = 0
    new: int = 0
    read: int = 0
    requests: int = 0
    lost: int = 0                                               # new transitions of withheld pages
    undone: int = 0                                             # openings that were withheld
    late: int = 0                                               # replays at the end
    ends: list[tuple[Session, str]] = field(default_factory=list)

    def say(self, word: Word, replayed: int = 0, new: int = 0, read: int = 0) -> None:
        self.lines.append(f"{word.shown} | {replayed} | {new} | {read}")
        self.output += word.frame
        self.replayed, self.new, self.read = self.replayed + replayed, self.new + new, self.read + read

    @property
    def people(self) -> str:
        return "".join(f"{line}\n" for line in self.lines)


WITHHELD: Final = Word("withheld", NOTICE)


def expected(limits: Limits, commands: list["i.Command"]) -> Told:              # type: ignore[name-defined]
    told, desk, room = Told(), Desk(limits.credit, limits.allowance, limits.symbols, limits.slots), limits.room
    if room < max(len(NO_MORE), len(FULL)):
        if room >= len(NOTICE):
            told.say(WITHHELD)
        return told
    why = None
    for at, c in enumerate(commands):
        if at == limits.most:
            why = Word("out of commands", NO_MORE)
            break
        if room < len(NOTICE) + owed(desk):
            why = Word("out of room", FULL)
            break
        s = one(c, desk)
        fits = room >= len(s.word.frame) + owed(s.desk)
        word = s.word if fits else WITHHELD
        told.say(word, s.replayed, s.new, s.read)
        told.requests += s.requests
        room -= len(word.frame)
        if not fits and (isinstance(c, Open) or isinstance(c, Tell) and c.event[0] == "p"):
            told.lost, told.undone = told.lost + s.new, told.undone + isinstance(c, Open)
            desk = replace(desk, left=desk.left - s.new, symbols=desk.symbols - s.read)
        else:
            desk = s.desk
        if desk.free + sum(s.aside for _, s in desk.table) + told.replayed != limits.credit or min(desk.free, desk.left, desk.symbols) < 0:
            fail("the model's accounts don't add up")
    if why:
        told.say(why)
        for name, s in reversed(desk.table):
            then, cost = replay(s, s.missing) if s.missing and not s.refused else (s, 0)
            told.requests += s.missing > 0 and not s.refused
            if then.missing and not then.refused:
                fail("the model leaves a replay undone")
            told.late += cost
            told.ends.append((then, last_frame(name, then).frame))
            told.say(last_frame(name, then), cost)
    if told.replayed > limits.credit or told.new > limits.allowance or told.read > limits.symbols or len(told.output) > limits.room or len(told.lines) > limits.most + 1 + limits.slots:
        fail("the model exceeds a limit")
    return told


# A second reader of the output, which knows none of the numbers ------------------------------------------------------------------

def heard(output: str) -> list[list[str]]:
    """The frames, each as its numbers, with a text as one of them."""
    frames, rest = list[list[str]](), output

    def number() -> str:
        nonlocal rest
        n, dot, rest = rest.partition(".")
        if not dot or not n.isdecimal():
            fail(f"the output isn't made of numbers: {output!r}")
        return n
    while rest:
        frame = [number()]
        kind = int(frame[0])
        frame += [number() for _ in range({2: 3, 3: 0, 4: 1, 6: 0, 7: 2, 8: 0, 9: 1, 11: 0, 12: 0, 13: 2, 14: 2, 15: 1, 16: 0, 17: 0, 18: 0, 19: 0, 20: 0, 21: 2, 22: 1}[kind])]
        if kind == 2:
            frame += [number() for _ in range(2 * int(frame[3]))]
        if kind in (15, 21):
            size = int(frame.pop())
            frame.append(rest[:size])
            rest = rest[size:]
            if len(frame[-1]) != size or not frame[-1].startswith("1."):
                fail(f"a text isn't whole: {output!r}")
        frames.append(frame)
    return frames


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

CALLERS: Final = 600
KINDS: Final = ("opened", "exhausted", "there", "suspended", "no such number", "declined", "unfunded", "no slot", "out of commands", "no text", "closed", "nobody",
                "out of input", "too long", "out of pages", "withheld", "out of room", "wrong number", "malformed", "damaged", "other query")


def busy(rng: random.Random, searches: list["i.Search"], pair: tuple[str, str]) -> list["i.Command"]:     # type: ignore[name-defined]
    """Some openings that come to their numbers, and then mostly pages and moves. The callers of ca25i/run.py seldom come that far."""
    commands, opened = list["i.Command"](), 0                   # type: ignore[name-defined]
    for _ in range(rng.randrange(1, 4)):
        of = rng.choice(searches)
        commands += [Open(of, of.text(rng.choice((0, 1, 8, len(of.made) // 2))), store=rng.choice(pair)), Tell(opened, "w9999")]
        opened += 1
    for _ in range(rng.randrange(4, 14)):
        place, quota = rng.randrange(opened), rng.choice((1, 3, 9, 30, 9999))
        commands.append(rng.choice((*[Tell(place, f"p{rng.randrange(1, 9)},{quota}")] * 6, *[Tell(place, rng.choice(pair))] * 2, Tell(place, "w9999"), Text(place), Close(place))))
    return commands


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(29)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    work, seen = list[tuple[str, str, int | None]](), dict.fromkeys(KINDS, 0)
    wrong = {FIRST_COME: list[tuple[str, int]](), AS_IT_WAS: list[tuple[str, int]](), REFUNDING_PEOPLE: list[tuple[str, int]]()}
    filled, lost, undone, late, silent = 0, 0, 0, 0, 0
    for n in range(CALLERS):
        commands = (i.caller if n % 3 == 0 else busy)(rng, searches, PAIRS[n % 4])
        free = expected(Limits(), commands)
        # Half of the credits are enough for all openings, and for some of the moves.
        opened = sum(int(line.split()[2]) for line in free.lines if line.startswith("opened"))
        credit, allowance, most = rng.choice((rng.randrange(free.replayed + 200), min(opened, 500) + rng.randrange(6))), rng.randrange(free.new + 1), rng.randrange(len(commands) + 2)
        for limits in (Limits(), Limits(credit, allowance, most=most), Limits(credit, free.new, symbols=rng.randrange(free.read + 1), slots=rng.randrange(4), most=most)):
            much = expected(limits, commands)
            old = q.expected(q.RESERVING, q.Limits(limits.credit, limits.allowance, limits.symbols, limits.slots, limits.most), commands)
            if much.people != old.text:
                fail(f"with much room the model isn't CA27Q's: {much.people}, {old.text}")
            work += [(request(way, limits, commands), much.output, None) for way in (BARE, BEFORE)]
            need = len(much.output)
            for room in {rng.randrange(6), rng.randrange(need + 1), rng.randrange(need // 2, need + 1), max(need - 1, 0), need}:
                full = replace(limits, room=room)
                told = expected(full, commands)
                work += [(request(PEOPLE, full, commands), told.people, None), (request(BARE, full, commands), told.output, room)]
                filled, lost, undone, late, silent = filled + (len(told.output) == room), lost + (told.lost > 0), undone + (told.undone > 0), late + (told.late > 0), silent + (told.lines == [])
                if n % 4 == 0 and room >= 3:            # those that open a desk
                    wrong[FIRST_COME].append((request(FIRST_COME, full, commands), room))
                    wrong[AS_IT_WAS].append((request(AS_IT_WAS, full, commands), room))
                if told.lost:
                    wrong[REFUNDING_PEOPLE].append((request(REFUNDING_PEOPLE, full, commands), limits.allowance))
                for what in seen:
                    seen[what] += what in told.people

    def compare(item: tuple[str, str, int | None]) -> None:
        asked, want, room = item
        if (got := v.ran(program, [asked])) != want:
            fail(f"{asked}: prints {got!r}; expected {want!r}")
        if room is not None and len(got) > room:
            fail(f"{asked}: prints {len(got)} symbols")

    def exceeds(way: str) -> Callable[[tuple[str, int]], bool]:
        def by(item: tuple[str, int]) -> bool:
            got = v.ran(program, [item[0]])
            return (sum(int(line.split(" | ")[-2]) for line in got.splitlines()) if way == REFUNDING_PEOPLE else len(got)) > item[1]
        return by
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
        over = {way: sum(pool.map(exceeds(way), asked)) for way, asked in wrong.items()}
    if min(*seen.values(), filled, lost, undone, late, silent) < 50 or min(over.values()) < 5:
        fail(f"the callers hardly reach some case: {seen}, {filled}, {lost}, {undone}, {late}, {silent}, {over}")
    print(f"callers: {len(work)} runs printed what is expected, of {CALLERS} callers, and none of the bare ones more than its room; runs that show each case: {seen}")
    print(f"in {lost} a withheld page did some work, in {undone} an opening was withheld, in {late} something was replayed at the end, {filled} used the last symbol of the room, and {silent} sent nothing")
    print(f"the wrong desks: more than the room was sent in {over[FIRST_COME]} of {len(wrong[FIRST_COME])} runs if nothing is kept, and in {over[AS_IT_WAS]} if growth is forgotten; "
          f"more new work than allowed was made in {over[REFUNDING_PEOPLE]} of {len(wrong[REFUNDING_PEOPLE])} runs with withheld pages if these are paid back")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def slices(program: Path, saved: Path, print_: int) -> None:
    rng, runs, notices, by_room, chains = random.Random(30), 0, 0, 0, 0
    for query, other, pair, extra in product(i.QUERIES, i.QUERIES[2:], PAIRS, (20, 60)):
        two = [i.search(saved, print_, query, 0), i.search(saved, print_, other, 3)]
        texts, answers, over = [of.text(0) for of in two], [list[str](), list[str]()], [False, False]
        for _ in range(10 ** 4):
            commands: list[i.Command] = [Open(of, text, store=store) for of, text, store in zip(two, texts, pair, strict=True)]     # type: ignore[name-defined]
            commands += [Tell(n, "w9999") for n in (0, 1)] + [Tell(rng.randrange(2), f"p{rng.randrange(1, 6)},{rng.choice((1, 7, 30, 9999))}") for _ in range(rng.randrange(1, 12))]
            commands += [Tell(rng.randrange(2), rng.choice("lc"))] * rng.randrange(2) + [Text(0)]
            room = 60 + sum(map(len, texts)) + extra + rng.randrange(20)
            shown = v.ran(program, [request(BARE, Limits(room=room, most=len(commands) - 1), commands)])
            frames = heard(shown)
            if len(shown) > room:
                fail(f"{len(shown)} symbols are printed into a room of {room}")
            runs += 1
            end = next(n for n, frame in enumerate(frames) if frame[0] in ("19", "20"))
            by_room += frames[end][0] == "20"
            for command, frame in zip(commands, frames[:end]):
                notices += frame[0] == "8"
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
    if min(notices, by_room) < 100:
        fail(f"little was withheld: {notices}, {by_room}")
    print(f"slices: {runs} runs, each from the last frames of the one before, gave all answers of both searches in {chains} pairs, each once; {notices} notices were sent, and {by_room} runs ended by the room")


# 5 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(of.made)
    two = lambda p: [Open(of, of.text(40), store=p[0]), Open(of, of.text(60), store=p[1])]                         # noqa: E731
    last = max(len(last_frame(1, Session(of, 90, 0)).frame), len(last_frame(1, Session(of, 60, 0)).frame))
    loads: list[tuple[str, Limits, Callable[[tuple[str, str]], list["i.Command"]]]] = [                            # type: ignore[name-defined]
        ("two opened, 40 and 60, and no room left", Limits(100, 9, 3 + 2 * last + 17, 10 ** 6, 2, 9), lambda p: [*two(p), Text(0), Text(0)]),
        ("both come there, and three pages of 40 of the first without room, with 100 allowed", Limits(100, 100, 3 + 2 * last + 29, 10 ** 6, 2, 7),
         lambda p: [*two(p), Tell(0, "w99"), Tell(1, "w99"), *[Tell(0, "p99,40")] * 3, Text(0)]),
        ("with more room, one page of 40 sent and one not, a page of 1, and a move", Limits(141, 100, 3 + 2 * last + 42, 10 ** 6, 2, 8),
         lambda p: [*two(p), Tell(0, "w99"), Tell(1, "w99"), *[Tell(0, "p99,40")] * 2, Tell(0, "p1,1"), Tell(0, p[1]), Text(0)]),
        (f"{end + 1}, one past the end, and no command left", Limits(end + 1, 9, 10 ** 6, 10 ** 6, 1, 1), lambda p: [Open(of, of.text(end + 1), store=p[0]), Text(0)])]
    print(f"the search {of.query} from 0 has {end} transitions")
    print("what is done | credit | allowance | room | symbols sent | made again | of them at the end | new | of them withheld | transitions that GHC counted")
    for what, limits, doings in loads:
        results = set()
        for pair in PAIRS:
            commands = doings(pair)
            want = expected(limits, commands)
            text, entries = b.profiled(program, request(BARE, limits, commands))
            made = entries - want.requests
            results.add((len(want.output), want.replayed, want.late, want.new, want.lost, made))
            if text != want.output or made != want.replayed + want.new:
                fail(f"{what}, {pair}: {made} transitions, {text[-300:]!r}; expected {want}")
        if len(results) != 1:
            fail(f"{what}: the stores differ: {results}")
        print(" | ".join(map(str, (what, limits.credit, limits.allowance, limits.room, *results.pop()))))


# 5 and 6 ------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = b.FREQUENT                        # every collection sees all live data; not timed
QUERY: Final = q.QUERY


@dataclass(frozen=True)
class Load:
    limits: Limits
    commands: list["i.Command"]     # type: ignore[name-defined]
    beside: bool = True             # CA27Q's desk does the same


def loads(number: int, text: str, store: str, of: "i.Search") -> dict[str, Load]:      # type: ignore[name-defined]
    open_, there, much = Open(of, text, store=store), Tell(0, f"w{number}"), 10 ** 7
    kept = [c for n in range(5) for c in (open_, Tell(n, f"w{number}"))]
    tight = len(written(14, 0, number)) + len(written(3)) + len(NOTICE) + 3 + len(written(21, 0, len(text))) + len(text)
    return {"one opening and its replay": Load(Limits(number, 0, much, much, 1), [open_, there, Text(0)]),
            "the replay at the end": Load(Limits(number, 0, much, much, 1, 1), [open_, Text(0)]),
            "a page of 1,000": Load(Limits(number, 1000, much, much, 1), [open_, there, Tell(0, "p99999,1000"), Text(0)]),
            "a page of 50,000": Load(Limits(number, 50000, much, much, 1), [open_, there, Tell(0, "p99999,50000"), Text(0)]),
            "a page of 50,000, withheld": Load(Limits(number, 50000, tight, much, 1), [open_, there, Tell(0, "p99999,50000"), Text(0)], False),
            "5,000 pages of 1": Load(Limits(number, HUGE, much, much, 1), [open_, there] + [Tell(0, "p1,1")] * 5000),
            "five openings, all kept": Load(Limits(5 * number, 0, much, much, 5), kept + [Text(n) for n in range(5)]),
            "the same, and 5,000 pages of 1": Load(Limits(5 * number, HUGE, much, much, 5), kept + [Tell(n % 5, "p1,1") for n in range(5000)])}


def memory(program: Path, saved: Path, print_: int) -> None:
    number = q.number_of(saved, "p8,999999")
    of = i.Search(QUERY, 0, print_, ())                         # the model isn't run here
    for store in "lc":
        for what, load in loads(number, of.text(number), store, of).items():
            live = m.sampled(program, request(BARE, load.limits, load.commands), FREQUENT).live
            if live > (150 if "50,000" in what else 10):
                fail(f"{what}, {store}: {live} MB are live")
    print(f"memory: with a number of {number} no load has more than 10 MB live, or 150 MB while a page of 50,000 is made")


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    number = q.number_of(saved, "p8,999999")
    of = i.Search(QUERY, 0, print_, ())
    asked: dict[tuple[str, str, str], str] = {}
    for store, name in (("l", "lists"), ("c", "compressed")):
        for what, load in loads(number, of.text(number), store, of).items():
            if load.beside:
                asked[name, what, "CA27Q"] = request(BEFORE, load.limits, load.commands)
            asked[name, what, "with a room"] = request(BARE, load.limits, load.commands)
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
        if desk == "CA27Q" and output != outputs[name, what, "with a room"]:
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

PROOFS: Final = ("CA29K/Right", "CA29K/Controls", *q.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca29k"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca29k", "out")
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
        counts(b.build(root, "ca29k", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
