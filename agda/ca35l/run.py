#!/usr/bin/env python3
"""Step CA35L: wishes that go on when a lookup makes a longer index, compiled, with their ways noted at once or only when they are needed, beside
CA34L's pool, where a wish ends with its version. What is told, the charge, each session's family, entry and places, each wish, each version, and what
each walk passes are compared after each command with an account that lists the assignments, follows each one, and keeps a set of places for each entry.
What a wish gives up is there worked out anew for each entry from the bits that were asked, and what several wishes have in common is the intersection
of sets; no ways are compared. It shares no code with the program. The work is counted, and the program is timed (doc/reports/REPORT-CA35L.md). Run by
hand; the study's check covers agda/clients/CA35L and agda/test/refused/CA35L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35l/run.py check'          answers, tables and work, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35l/run.py record'         the same, but write agda/ca35l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35l/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The work is counted by GHC (`-fhpc`). The program that is timed is built apart. The Agda sources and the code that Agda generates are not
changed. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from ast import literal_eval
from collections import Counter
from collections.abc import Iterator, Mapping
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from functools import cached_property
from itertools import product
from pathlib import Path
from typing import Final, Literal, NoReturn, assert_never

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35l" / "recorded.txt"
# One request about one key with the answers 7 and 8, and what can be wrong around it
ONE: Final = "1 1 0 0 2 0 0 7 0 8"
MALFORMED: Final = ("a", "ak", "ak 2", f"ak 2 9 1 {ONE} 1 0 1", f"ak 2 9 1 {ONE} 1 0 0 1", f"ak 2 9 1 {ONE}", f"ak 2 9 1 {ONE} 1", f"ak 2 9 1 {ONE} 1 5 0 0 0", f"ak 2 9 1 {ONE} 1 6 0", f"ak 2 9 1 {ONE} 1 2 0",
                    f"ak 2 9 1 {ONE} 1 4 0 2 1", f"ak 2 9 1 {ONE} 1 0 0 7", f"ik 2 9 1 {ONE} 1 0 0", f"aa 2 9 1 {ONE} 1 0 0", f"a 2 9 1 {ONE} 1 0 0", "ak 2 9 1 1 1 0 0 3 0 0")
# Who answers, as the program calls it. The account has one policy for each.
WAYS: Final = {"a": "carried, noted at once", "d": "carried, noted when needed", "n": "ending with the version (CA34L)"}


type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35l: {message}")


@dataclass(frozen=True)
class Leaf:
    value: int | None


@dataclass(frozen=True)
class Draw:
    key: int
    left: "Tree"
    right: "Tree"


type Tree = Leaf | Draw


def written(t: Tree) -> list[int]:
    match t:
        case Leaf(value):
            return [1] if value is None else [0, value]
        case Draw(key, left, right):
            return [2, key, *written(left), *written(right)]


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def numbers(self) -> list[int]:
        flat = [n for pair in self.given for n in pair]
        return [self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)]


@dataclass(frozen=True)
class Open:
    query: int


@dataclass(frozen=True)
class Fork:
    name: int


@dataclass(frozen=True)
class Lookup:
    name: int
    number: int


@dataclass(frozen=True)
class Release:
    name: int


@dataclass(frozen=True)
class Clear:
    name: int
    bits: tuple[int, ...]


type Command = Open | Fork | Lookup | Release | Clear


def command_numbers(c: Command) -> list[int]:
    match c:
        case Open(query):
            return [0, query]
        case Fork(name):
            return [1, name]
        case Lookup(name, number):
            return [2, name, number]
        case Release(name):
            return [3, name]
        case Clear(name, bits):
            return [4, name, len(bits), *bits]
        case _:
            assert_never(c)


@dataclass(frozen=True)
class History:
    slots: int
    budget: int
    queries: tuple[Query, ...]
    commands: tuple[Command, ...]

    def text(self, engine: str) -> str:
        numbers = [self.slots, self.budget, len(self.queries), *(n for q in self.queries for n in q.numbers()), len(self.commands),
                   *(n for c in self.commands for n in command_numbers(c))]
        return " ".join([engine, *map(str, numbers)])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, and the ones that win are kept. A session is the set of the places
# it has, each named by the bits that were taken at drawn keys, with a number that says which copy it is. It keeps no tree.

@dataclass(frozen=True)
class Followed:
    fate: Fate
    value: int | None
    route: tuple[tuple[int, int], ...]


def followed(t: Tree, value: Mapping[int, int], given: Mapping[int, int], fuel: int) -> Followed:
    route: dict[int, int] = {}
    while isinstance(t, Draw):
        if t.key not in given and t.key not in route:
            if len(route) == fuel:
                return Followed("halted", None, tuple(route.items()))
            route[t.key] = value[t.key]
        t = t.right if value[t.key] else t.left
    return Followed("lost" if t.value is None else "won", t.value, tuple(route.items()))


@dataclass(frozen=True)
class Listed:
    row: tuple[int, ...]
    end: Followed

    def bits(self) -> str:
        return "".join(map(str, self.row))

    def text(self) -> str:
        return " ".join([self.bits(), str(self.end.value), *(f"{k}:{b}" for k, b in self.end.route)])


def winners(q: Query) -> list[Listed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Listed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            end = followed(q.tree, given | value, given, q.fuel)
            if end.fate == "won":
                listed.append(Listed(row, end))
    return listed


type Taken = tuple[tuple[int, int], ...]
# A place: how many open keys were read before it, and the bits taken at those that a path there had drawn
type Spot = tuple[int, Taken]


@dataclass(frozen=True)
class Account:
    query: Query
    rows: list[Listed]

    @cached_property
    def opens(self) -> list[int]:
        given = dict(self.query.given)
        return [n for n, k in enumerate(self.query.keys) if k not in given and k not in self.query.keys[:n]]

    def onward(self, at: Spot, bit: int) -> Spot:
        """The next place. Its name has the bit if some path that fits the bits so far drew the key."""
        key = self.query.keys[self.opens[at[0]]]
        drawn = any(key in dict(r.end.route) for r in self.rows if all(dict(r.end.route).get(k, b) == b for k, b in at[1]))
        return at[0] + 1, (*at[1], (key, bit)) if drawn else at[1]

    def way(self, k: int) -> list[Spot]:
        at: Spot = (0, ())
        way: list[Spot] = []
        for n in self.opens:
            way.append(at)
            at = self.onward(at, self.rows[k].row[n])
        return way




@dataclass
class Entry:
    """The places that sessions refer to, and its identity. No entry is ever changed."""
    identity: int
    places: frozenset[Spot]


@dataclass
class Held:
    """A session: its name, the session that its family began with, its request, and what it refers to"""
    name: int
    family: int
    about: Account
    entry: Entry | None

    @property
    def places(self) -> frozenset[Spot]:
        return self.entry.places if self.entry else frozenset()


@dataclass
class Asked:
    """A wish: the entry that the session has, the bits that were asked, what is written of them, and what it gives up"""
    entry: Entry
    bits: tuple[int, ...]
    written: tuple[int, ...]
    gives: frozenset[Spot]


@dataclass
class Keeper:
    """The pool of the account. The session that was used last comes first."""
    history: History
    accounts: tuple[Account, ...]
    policy: str
    sessions: list[Held] = field(default_factory=list)
    wishes: dict[int, Asked] = field(default_factory=dict)
    names: int = 0
    identities: int = 0
    seen: Counter[str] = field(default_factory=Counter)
    # The versions whose wishes are all noted, and what each walk of the last command passed
    noted: set[int] = field(default_factory=set)
    passed: list[int] = field(default_factory=list)

    def entries(self, but: tuple[Held, ...] = ()) -> list[Entry]:
        """Each entry once, in the order of last use. An entry of the sessions `but` is listed only if another one refers to it."""
        found: list[Entry] = []
        for s in self.sessions:
            if not any(s is t for t in but) and s.entry and not any(s.entry is e for e in found):
                found.append(s.entry)
        return found

    def total(self, but: tuple[Held, ...] = ()) -> int:
        return sum(len(e.places) for e in self.entries(but))

    def new_name(self) -> int:
        self.names += 1
        return self.names - 1

    def line(self) -> str:
        """The charge, the sessions and the wishes, each in the order of the names"""
        return " ".join([str(self.total()), *(f"{s.name}:{s.family}:{s.entry.identity if s.entry else '-'}:{len(s.places)}" for s in sorted(self.sessions, key=lambda s: s.name)), "|",
                         *(f"{n}@{w.entry.identity}/{''.join(map(str, w.written))}" for n, w in sorted(self.wishes.items()))])

    def book(self) -> str:
        """Each version, with how many have it, its places, and how many of those that have it wish"""
        return " ".join(["|", *(f"{e.identity}:{len(having)}:{len(e.places)}:{sum(s.name in self.wishes for s in having)}"
                                for e in sorted(self.entries(), key=lambda e: e.identity) for having in [[s for s in self.sessions if s.entry is e]])])

    def nothing_waits(self) -> None:
        """By places: if all that have a version wish, no place is given up by all of them."""
        for e in self.entries():
            having = [s for s in self.sessions if s.entry is e]
            if any(self.wishes[s.name].entry is not e for s in having if s.name in self.wishes):
                fail("a wish is about another version than its session's")
            if all(s.name in self.wishes for s in having):
                self.seen["states in which all with a version wish and nothing can go"] += 1
                if frozenset.intersection(*(self.wishes[s.name].gives for s in having)):
                    fail("places wait, though all give them up")

    def renewed(self, who: tuple[Held, ...], places: frozenset[Spot]) -> bool:
        """These sessions get a new entry, if there is room for all of its places beside the entries of the others."""
        if fits := self.total(who) + len(places) <= self.history.budget:
            entry = Entry(self.identities, places)
            self.identities += 1
            for s in who:
                s.entry = entry
        return fits

    def lookup(self, s: Held, number: int) -> str:
        rows = s.about.rows
        if number >= len(rows):
            return "none;"
        way = s.about.way(number)
        if any(spot not in s.places for spot in way):
            self.renewed(self.relatives(s), s.places | frozenset(way))
        return rows[number].text() + ";"

    def smaller(self, s: Held, bits: tuple[int, ...]) -> frozenset[Spot]:
        """The places that are left without this part. The way down to it stays."""
        at: Spot = (0, ())
        above: list[Spot] = []
        for bit in bits:
            if at not in s.places:
                return s.places
            above.append(at)
            at = s.about.onward(at, bit)
        depth, taken = at
        return frozenset(p for p in s.places if p[0] < depth or p[1][:len(taken)] != taken) | frozenset(above)

    def walked(self, s: Held, bits: tuple[int, ...]) -> tuple[int, ...]:
        """What is written of a way: 0 where no path drew the key. A walk stops at an unread place. CA34L writes one 0 there, and this step the bits that are left.
        Below the last key there is nothing to read, and either way is one 0. The places that are passed are counted."""
        at: Spot = (0, ())
        way: list[int] = []
        for passed, bit in enumerate(bits):
            if at not in s.places:
                self.passed.append(passed)
                return (*way, 0) if self.policy == "n" or at[0] == len(s.about.opens) else (*way, *bits[passed:])
            below = s.about.onward(at, bit)
            way.append(bit if below[1] != at[1] else 0)
            at = below
        self.passed.append(len(bits))
        return tuple(way)

    def wish(self, s: Held, bits: tuple[int, ...], written: tuple[int, ...]) -> None:
        if s.entry is None:
            fail("a wish without a version")
        self.wishes[s.name] = Asked(s.entry, bits, written, s.places - self.smaller(s, bits))

    def noted_in_time(self, s: Held) -> bool:
        """Only for the policy `d`, before s clears or goes. Is its own way to be noted, too?"""
        if s.entry is None:
            return False
        if s.entry.identity in self.noted:
            return True
        rest = [t for t in self.sessions if t is not s and t.entry is s.entry]
        if any(t.name not in self.wishes for t in rest):
            return False
        for t in rest:
            self.wishes[t.name].written = self.walked(t, self.wishes[t.name].written)
        self.noted.add(s.entry.identity)
        return True

    def carry(self) -> None:
        """The wishes about an entry that has been replaced are about the new one."""
        for s in self.sessions:
            w = self.wishes.get(s.name)
            if w and s.entry and w.entry is not s.entry:
                before = w.gives
                self.wish(s, w.bits, self.walked(s, w.written) if self.policy == "a" else w.written)
                self.seen[f"{WAYS[self.policy]}: wishes that go on"] += 1
                self.seen[f"{WAYS[self.policy]}: wishes that give up more in the longer index"] += len(self.wishes[s.name].gives) > len(before)

    def relatives(self, s: Held) -> tuple[Held, ...]:
        """All of the family that have the same places, or none"""
        return tuple(t for t in self.sessions if t.family == s.family and (t.entry is None or t.entry is s.entry))

    def expire(self) -> None:
        """A wish is about an entry that its session has."""
        having = {s.name: s.entry for s in self.sessions}
        for name in [n for n, w in self.wishes.items() if having.get(n) is not w.entry]:
            del self.wishes[name]
            self.seen["wishes that end since the version was replaced"] += self.policy == "n"

    def settle(self, entry: Entry | None) -> str:
        """What came of it"""
        holders = [s for s in self.sessions if s.entry is entry]
        if entry is None or not holders:
            return "nobody has the version"
        asked = [self.wishes[s.name] for s in holders if s.name in self.wishes]
        if len(asked) < len(holders):
            return "somebody keeps the version"
        all_give = frozenset.intersection(*(w.gives for w in asked))
        if not all_give:
            return "nothing would be given back"
        if not self.renewed(self.relatives(holders[0]), entry.places - all_give):
            fail("a smaller index has no room")
        for s in holders:
            del self.wishes[s.name]
        return "given back, by several" if len(holders) > 1 else "given back, by one"

    def came(self, when: str, what: str) -> None:
        self.seen[f"{WAYS[self.policy]}, {when}: {what}"] += 1

    def told(self, c: Command) -> str:
        said = self.done(c)
        about = {w.entry.identity for w in self.wishes.values()}
        self.noted &= about
        return said

    def done(self, c: Command) -> str:
        if isinstance(c, Open):
            if len(self.sessions) >= self.history.slots:
                return "no slot"
            name = self.new_name()
            self.sessions.insert(0, Held(name, name, self.accounts[c.query], None))
            return f"new {self.sessions[0].name}"
        s = next((s for s in self.sessions if s.name == c.name), None)
        if s is None:
            return "no session"
        own = self.policy == "d" and isinstance(c, Clear | Release) and self.noted_in_time(s)
        if isinstance(c, Fork) and len(self.sessions) >= self.history.slots:
            return "no slot"
        self.sessions.remove(s)
        forgotten = self.wishes.pop(s.name, None) if isinstance(c, Lookup | Release | Clear) else None
        if forgotten and not isinstance(c, Clear):
            self.seen["wishes that end by a lookup" if isinstance(c, Lookup) else "wishes that end by a release"] += self.policy == "n"
        if isinstance(c, Release):
            if s.entry:
                self.came("a release", self.settle(s.entry))
            return "released"
        self.sessions.insert(0, s)
        match c:
            case Lookup(_, number):
                reply = self.lookup(s, number)
                if self.policy != "n":
                    self.carry()
                self.expire()
                return reply
            case Clear(_, bits):
                if s.entry:
                    self.wish(s, bits, self.walked(s, bits) if self.policy != "d" or own else bits)
                    self.came("a clear", self.settle(s.entry))
                return "cleared"
            case Fork():
                self.sessions.insert(0, Held(self.new_name(), s.family, s.about, s.entry))
                return f"shared {self.sessions[0].name}"
            case _:
                assert_never(c)


def covered(t: Tree, known: frozenset[int]) -> bool:
    return isinstance(t, Leaf) or (t.key in known and covered(t.left, known) and covered(t.right, known))


def small(rng: random.Random) -> Iterator[Query]:
    def tree(depth: int) -> Tree:
        if depth == 0 or rng.random() < .15:
            return Leaf(rng.choice((None, None, 7, 7, 8)))
        return Draw(rng.randrange(4), tree(depth - 1), tree(depth - 1))

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for _ in range(30):
        t = tree(4)
        for keys, given in product(words, presets):
            # The latest decision on a key comes first, and the first one counts.
            settled = tuple(dict(reversed(given)).items())
            if covered(t, frozenset(keys) | {k for k, _ in given}):
                yield from (Query(fuel, keys, settled, t) for fuel in range(5))


# ---------------------------------------------------------------------------------------------------------------------
# The program, and what one run of it does

@dataclass(frozen=True)
class Program:
    path: Path
    mixes: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]:
        """One answer for each request. An answer of several lines ends with the line `end`."""
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.path)], input="\n".join(requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "HPCTIXFILE": str(counts)}, cwd=self.path.parent)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        answers = done.stdout.removesuffix("\nend\n").split("\nend\n") if done.stdout.endswith("\nend\n") else done.stdout.splitlines()
        if len(answers) != len(requests):
            fail(f"{len(requests)} requests, {len(answers)} lines")
        return answers

    def functions(self, counts: str, module: str) -> dict[str, int]:
        """How often each function of the generated module was entered."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.mixes / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        entered = Counter[str]()
        for box, n in zip(boxes, ticks[2].split(","), strict=True):
            if found := re.fullmatch(r'''TopLevelBox \["(?:du|d)_([\w']+?)_\d+"\]''', box):
                entered[found[1]] += int(n)
        return entered

    def work(self, request: str) -> tuple[str, str]:
        counts = self.path.parent / "one.tix"
        answer = self.ask([request], counts)[0]
        return answer, counts.read_text()


def built(root: Path, driver: str, *flags: str) -> Program:
    place = root / driver
    for part in ("src", "clients", "ca35l"):
        shutil.copytree(HERE / part, place / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={place / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), f"{driver}.agda"], cwd=place / "ca35l",
                          capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{driver} is not compiled: {done.stdout}{done.stderr}")
    return Program(place / "out" / driver, place / "ca35l" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def some_commands(rng: random.Random, accounts: tuple[Account, ...], slots: int, size: int) -> tuple[Command, ...]:
    """Mostly about sessions that are there, and now and then about a name that was released or that nobody has had"""
    commands: list[Command] = [Open(0)]
    names, there = 1, [0]
    most = max(len(a.rows) for a in accounts)
    while len(commands) < size:
        name = rng.choice(there) if there and rng.random() < .93 else rng.randrange(names + 2)
        match rng.choices(("open", "fork", "lookup", "release", "clear"), (2, 5, 8, 4, 9))[0]:
            case "open":
                commands.append(Open(rng.randrange(len(accounts))))
                new = True
            case "fork":
                commands.append(Fork(name))
                new = name in there
            case "lookup":
                commands.append(Lookup(name, rng.randrange(most + 2)))
                new = False
            case "release":
                commands.append(Release(name))
                there = [n for n in there if n != name]
                new = False
            case _:
                commands.append(Clear(name, tuple(rng.randrange(2) for _ in range(rng.choice((0, 0, 1, 1, 2, 3))))))
                new = False
        if new and len(there) < slots:
            there.append(names)
            names += 1
    return tuple(commands)


def in_order(line: str) -> str:
    """The parts of a line, each in the order of its names. A wish is known by its session."""
    head, *parts = line.split(" |")
    charge, *members = head.split()
    return " | ".join(" ".join(p) for p in [[charge, *sorted(members, key=first)], *(sorted(p.split(), key=first) for p in parts)]).replace("  ", " ").strip()


def first(word: str) -> int:
    return int(re.split("[:@]", word)[0])


def compared(program: Program) -> list[str]:
    rng = random.Random(33)
    seen = Counter[str]()
    accounts = [Account(q, winners(q)) for q in small(random.Random(22))]
    seen["requests"] = len(accounts)
    asked: list[History] = []
    for account in accounts:
        chosen = (account, *rng.sample(accounts, rng.randrange(3)))
        width = max(len(a.opens) for a in chosen)
        for budget in (0, width, 2 * width + 1, 1000):
            slots = rng.randrange(1, 6)
            asked.append(History(slots, budget, tuple(a.query for a in chosen), some_commands(rng, chosen, slots, 24)))
    known = {id(a.query): a for a in accounts}
    said: dict[str, list[str]] = {way: [] for way in WAYS}
    booked: dict[str, list[str]] = {way: [] for way in WAYS}
    charged: dict[str, list[list[int]]] = {way: [] for way in WAYS}
    passes: dict[str, list[list[list[int]]]] = {way: [] for way in WAYS}
    for policy in WAYS:
        for h in asked:
            pool = Keeper(h, tuple(known[id(q)] for q in h.queries), policy)
            lines, books, charges, passed = list[str](), list[str](), list[int](), list[list[int]]()
            for c in h.commands:
                before = pool.total()
                pool.passed.clear()
                lines.append(pool.told(c))
                books.append(in_order(pool.line() + " " + pool.book()))
                charges.append(pool.total())
                passed.append(sorted(pool.passed))
                if pool.total() > h.budget or len(pool.sessions) > h.slots or len(pool.wishes) > len(pool.sessions):
                    fail("the account passes its own limits")
                pool.nothing_waits()
                if isinstance(c, Clear | Release | Fork) and pool.total() > before:
                    fail(f"{c}: charged {before} before and {pool.total()} after")
            seen += pool.seen
            said[policy].append("\n".join(lines))
            booked[policy].append("\n".join(books))
            charged[policy].append(charges)
            passes[policy].append(passed)
    seen["histories"], seen["commands in them"] = len(asked), sum(len(h.commands) for h in asked)
    if charged["a"] != charged["d"]:
        fail("the charge depends on when the ways are noted")
    for early, late in zip(passes["a"], passes["d"], strict=True):
        ahead = [0, 0]
        for now, then in zip(early, late, strict=True):
            ahead = [ahead[0] + len(now) - len(then), ahead[1] + sum(now) - sum(then)]
            if min(ahead) < 0:
                fail("ways that are noted when needed walk more than ways that are noted at once")
    pairs = list(zip(charged["a"], charged["n"], strict=True))
    seen["histories in which carried wishes charge less after some command"] = sum(any(a < b for a, b in zip(mine, theirs, strict=True)) for mine, theirs in pairs)
    # Room that is given back earlier can go to a longer index, so this can happen.
    more = sum(any(a > b for a, b in zip(mine, theirs, strict=True)) for mine, theirs in pairs)
    for way, name in WAYS.items():
        # The places after each command, added up
        seen[f"{name}: places in all states"] = sum(map(sum, charged[way]))
        seen[f"{name}: walks"] = sum(len(row) for history in passes[way] for row in history)
        seen[f"{name}: places passed by the walks"] = sum(sum(row) for history in passes[way] for row in history)
    if not said["n"] == said["a"] == said["d"]:
        fail("the words depend on the policy")
    engines = [way + demand for way in WAYS for demand in "kcw"] + ["xc"]
    # Each engine is a run of its own.
    with ThreadPoolExecutor(4) as pool_of_runs:
        answers = dict(zip(engines, pool_of_runs.map(lambda engine: program.ask([h.text(engine) for h in asked], program.path.parent / f"{engine}.tix"), engines), strict=True))
    for engine, wanted in {**{way + "k": said[way] for way in WAYS}, **{way + "c": booked[way] for way in WAYS}, **{way + "w": ["\n".join(" ".join(map(str, row)) for row in p) for p in passes[way]] for way in WAYS}}.items():
        for h, answer, want in zip(asked, answers[engine], wanted, strict=True):
            match engine[1]:
                case "c":
                    got = "\n".join(map(in_order, answer.splitlines()))
                case "w":
                    # For CA34L the program prints one number for each command, also where there is no walk.
                    got, want = ("\n".join(" ".join(n for n in sorted(line.split(), key=int) if engine != "nw" or n != "0") for line in text.split("\n")) for text in (answer, want))
                case _:
                    got = answer
            if got != want:
                fail(f"{h.text(engine)}: the program prints {got}; expected {want}")
    wrong = sum([in_order(line).split(" |")[0] for line in got.splitlines()] != [line.split(" |")[0] for line in want.splitlines()] for got, want in zip(answers["xc"], booked["a"], strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not wrong or not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return ["compared, each history, for each of the three: what is told; after each command the charge, each session's family, entry and places, each wish, and each version with how",
            "many have it, its places, and how many wish; and for each command the places that each walk passes.",
            *(f"{name}: {amount}" for name, amount in sorted(seen.items())), f"histories in which carried wishes charge more after some command: {more}",
            f"noticed: with old normal forms carried, the sessions are others in {wrong} histories",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger histories: a full tree over the last four of the keys, whose leaf number is made of the bits in the order of the draws. Every fourth leaf
# fails. No path draws the keys before the last four, so there each place has two names. Number 5 reads one place for each key.

SESSIONS: Final = (2, 32, 256, 4096)
COMMANDS: Final = 2048
# With eight keys, and with 48, where a way is long and saves as little
WIDTHS: Final = (8, 48)
DEMANDS: Final = {"k": "replies only", "r": "replies and charge"}
CHARGED: Final = "r"


@dataclass(frozen=True)
class Load:
    name: str
    engine: str
    history: History
    want: str
    # How many wishes stay to the end, if the history is one that measures them
    stay: int = 0

    @property
    def way(self) -> str:
        return f"{WAYS[self.engine[0]]}, {DEMANDS[self.engine[1]]}"


def full(keys: tuple[int, ...], number: int = 0) -> Tree:
    if not keys:
        return Leaf(number if number % 4 else None)
    return Draw(keys[0], full(keys[1:], 2 * number), full(keys[1:], 2 * number + 1))


def winner(width: int, drawn: tuple[int, ...], k: int) -> str:
    """The k-th success, for a small k: the first rows, listed one by one"""
    found = 0
    for row in range(2 ** width):
        bits = f"{row:0{width}b}"
        number = int("".join(bits[n] for n in drawn), 2)
        if number % 4:
            if found == k:
                return " ".join([bits, str(number), *(f"{n}:{bits[n]}" for n in drawn)])
            found += 1
    fail(f"there is no number {k}")


def loads() -> Iterator[Load]:
    for width in WIDTHS:
        drawn = tuple(range(width - 1, width - 5, -1))
        query = Query(len(drawn), tuple(range(width)), (), full(drawn))
        reply = winner(width, drawn, 5) + ";"
        row = tuple(map(int, reply.split()[0]))
        # The way to the last place that number 5 reads, and the same way with the other name of a key that no path draws
        last = row[:-1]
        other = (1 - last[0], *last[1:])
        for size in SESSIONS if width == WIDTHS[0] else SESSIONS[1:3]:
            names = range(size)
            hot: tuple[Command, ...] = (Open(0), Lookup(0, 5), *(Fork(0) for _ in names[1:]))
            born = ["new 0", reply, *(f"shared {n}" for n in names[1:])]
            turns = max(1, COMMANDS // size)
            # At the first key that some path draws, one half goes to each side.
            sides = [(*row[:width - 4], b) for b in (0, 1)]
            asked: tuple[Command, ...] = (*(Clear(n, (last, other)[n % 2]) for n in names), Lookup(0, 5))
            # The numbers 0 to 11 have the paths that win. Each turn has a family of its own.
            rows = [winner(width, drawn, k) + ";" for k in range(12)]
            families = max(1, 512 // size)
            reading: list[Command] = []
            heard: list[str] = []
            for turn in range(families):
                first = turn * size
                reading += [Open(0), Lookup(first, 5), *(Fork(first) for _ in names[1:]), *(Clear(first + n, sides[0]) for n in names[1:]), *(Lookup(first, k) for k in range(12)),
                            Release(first), *(Release(first + n) for n in names[1:])]
                heard += [f"new {first}", reply, *(f"shared {first + n}" for n in names[1:]), *["cleared"] * (size - 1), *rows, *["released"] * size]
            plans: list[tuple[str, tuple[Command, ...], list[str], int]] = [
                (f"all but one give up one side, that one reads on in 12 lookups and goes, then the others go; {families} famil{'ies' if families > 1 else 'y'}", tuple(reading), heard, 0),
                # Half of them use the one name, and half the other. All ask, and then one of them looks up again.
                (f"all ask for the last place under two names, then a lookup; {turns:,} round{'s' * (turns > 1)}", (*hot, *asked * turns),
                 [*born, *[*["cleared"] * size, reply] * turns], 0),
                # From here on there is nothing to gain.
                ("2,048 clears of the last place while a sibling keeps the index", (*hot, *(Clear(n % (size - 1), last) for n in range(COMMANDS))), [*born, *["cleared"] * COMMANDS], 0),
                ("all ask, half of them for the other side of a key that is drawn, and 2,048 more clears", (*hot, *(Clear(n, sides[n % 2]) for n in names), *(Clear(n % size, sides[n % size % 2]) for n in range(COMMANDS))),
                 [*born, *["cleared"] * (size + COMMANDS)], 0),
                ("many families, each gets its index, clears the last place and goes", (*(Open(0) for _ in names), *(c for n in names for c in (Lookup(n, 5), Clear(n, last), Release(n)))),
                 [*(f"new {n}" for n in names), *[reply, "cleared", "released"] * size], 0),
                # The wishes stay while the one that keeps the index looks up.
                ("all but one ask for the last place, and that one makes 2,048 lookups", (*hot, *(Clear(n, last) for n in names[:-1]), *(Lookup(size - 1, 5),) * COMMANDS), [*born, *["cleared"] * (size - 1), *[reply] * COMMANDS], size - 1)]
            for title, commands, lines, stay in plans:
                for way in WAYS:
                    for demand in DEMANDS:
                        yield Load(f"{width} keys, {size} sessions: {title}", way + demand, History(size, 2 * size * width, (query,), commands), "\n".join(lines), stay)


def parted(item: Load, text: str) -> tuple[str, list[int]]:
    """The replies, and the charges before them if they are told"""
    if item.engine[1] != CHARGED:
        return text, []
    pairs = [line.split(" ", 1) for line in text.splitlines()]
    return "\n".join(reply for _, reply in pairs), [int(charge) for charge, _ in pairs]


def counted(program: Program) -> list[str]:
    lines = ["16 paths over the last four keys. What one history enters. Walk: how often a node is met by a walk that writes a way. Names: how often a node, or an end, is met by a search or a",
             "change under one name or version in a map. Common: how often one is met when the common part is made. Then the most places that are charged, those at the end, and the mean over",
             "all commands.",
             "history | wishes | walk | names | common | most charged | charged at the end | charged on average"]
    for item in loads():
        if item.engine[1] != CHARGED:
            continue
        answer, text = program.work(item.history.text(item.engine))
        replies, charges = parted(item, answer)
        way = item.engine[0]
        if replies != item.want:
            fail(f"{item.name}, {item.way}: {replies[:500]}; expected {item.want[:500]}")
        if max(charges) > item.history.budget:
            fail(f"{item.name}, {item.way}: more is charged than the budget")
        index, own = program.functions(text, "CA32K.Index"), program.functions(text, "CA33S.Wished")
        walk = program.functions(text, "CA35L.Noted")["noted"], program.functions(text, "CA34L.Normal")["normal"]
        names = index["find"] + index["put"] + index["drop"]
        if not names or walk[way == "a" or way == "d"]:
            fail(f"{item.name}, {item.way}: a count is missing, or one way does what another should: {names}, {walk}")
        lines.append(" | ".join([item.name, WAYS[way], *map(str, (sum(walk), names, own["agreed'45'in"], max(charges), charges[-1])), f"{sum(charges) / len(charges):.1f}"]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"


@dataclass(frozen=True)
class Sample:
    elapsed: float
    allocated: float
    live: float


def timed(program: Path, requests: list[str], want: str, charged: bool, *options: str) -> Sample:
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{HEAP}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input="\n".join(requests),
                              capture_output=True, text=True, timeout=LIMIT)
        if done.returncode != 0 or (re.sub(r"^\d+ ", "", done.stdout, flags=re.MULTILINE) if charged else done.stdout) != want:
            fail(f"{requests[0][:200]}: the timed program stopped or prints something else: {done.stderr}")
        table: dict[str, str] = dict(literal_eval("\n".join(numbers.read_text().splitlines()[1:])))
    return Sample(1000 * float(table["total_wall_seconds"]), int(table["bytes allocated"]) / 1e6, int(table["max_bytes_used"]) / 1e6)


def left_live(program: Path, request: str, charge: int) -> int:
    """The live bytes shortly before the end: the median of nine collections. In the last ones the state may no longer be needed."""
    with tempfile.TemporaryDirectory() as name:
        log = Path(name) / "gc"
        done = subprocess.run([str(program), "+RTS", f"-M{HEAP}", f"-S{log}", "-G1", "-A64k", "-F0.1", "-RTS"], input=request, capture_output=True, text=True, timeout=LIMIT)
        if done.returncode != 0 or done.stdout != f"{charge}\nend\n":
            fail(f"{request[:200]}: another charge at the end: {done.stdout}")
        rows = [line.split() for line in log.read_text().splitlines() if re.match(r"\s*\d+\s+\d+\s+\d+\s+\d+\.", line)]
    return int(statistics.median_low([int(row[2]) for row in rows[-13:-4]]))


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.2f} ({min(values):.2f}-{max(values):.2f})"


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], str]] = [("start and stop", "-", [], "")]
    plan.extend((item.name, item.way, [item.history.text(item.engine)], item.want + "\nend\n") for item in loads())
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "history", "way", "histories", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 13 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want, engine.endswith(DEMANDS[CHARGED]))
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k")
    print("history | way | histories | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = timed(program, requests, want, engine.endswith(DEMANDS[CHARGED]), "-G1", "-A64k").live
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")
    print("what is remembered, measured apart: live data near the end of the lookups, when only the state is kept, in one more run with -G1 -A64k -F0.1")
    print("history | wishes that stay | live KB, noted at once | noted when needed | CA34L | bytes for each wish more than CA34L: noted at once, noted when needed")
    for item in loads():
        if item.stay > 100 and item.engine == "nk":
            width = len(item.history.queries[0].keys)
            early, late, before = (left_live(program, item.history.text(way + "q"), width) for way in WAYS)
            print(f"{item.name} | {item.stay} | {early / 1e3:.1f} | {late / 1e3:.1f} | {before / 1e3:.1f} | {(early - before) / item.stay:.0f}, {(late - before) / item.stay:.0f}")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = built(Path(name), "Main", "-fhpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                measured(built(Path(name), "Main", "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
