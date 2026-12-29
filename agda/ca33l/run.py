#!/usr/bin/env python3
"""Step CA33L: CA31L's families with clears that are remembered, compiled, beside CA31L's own clears and CA32L's thrifty ones. What is told, the
charge, each session's family, entry and places, and each wish after each command are compared with an account that lists the assignments, follows
each one, and keeps a set of places for each entry. It shares no code with the program. The places that each way gives back are compared, the work
is counted, and the program is timed on the same histories in all three ways (doc/reports/REPORT-CA33L.md).
Run by hand; the study's check covers agda/clients/CA33L and agda/test/refused/CA33L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33l/run.py check'          answers, tables and work, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33l/run.py record'         the same, but write agda/ca33l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33l/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from dataclasses import dataclass, field
from functools import cached_property
from itertools import product
from pathlib import Path
from typing import Final, Literal, NoReturn, assert_never

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca33l" / "recorded.txt"
# One request about one key with the answers 7 and 8, and what can be wrong around it
ONE: Final = "1 1 0 0 2 0 0 7 0 8"
MALFORMED: Final = ("w", "wk", "wk 2", f"wk 2 9 1 {ONE} 1 0 1", f"wk 2 9 1 {ONE} 1 0 0 1", f"wk 2 9 1 {ONE}", f"wk 2 9 1 {ONE} 1", f"wk 2 9 1 {ONE} 1 5 0 0 0", f"wk 2 9 1 {ONE} 1 6 0", f"wk 2 9 1 {ONE} 1 2 0",
                    f"wk 2 9 1 {ONE} 1 4 0 2 1", f"wk 2 9 1 {ONE} 1 0 0 7", f"ak 2 9 1 {ONE} 1 0 0", f"wa 2 9 1 {ONE} 1 0 0", f"w 2 9 1 {ONE} 1 0 0", "wk 2 9 1 1 1 0 0 3 0 0")
# Whose clear is made, as the program calls it
WAYS: Final = {"o": "for itself", "t": "thrifty", "w": "remembered"}

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33l: {message}")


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
    """A wish: the entry that the session had, and the way down to what it gives up"""
    entry: Entry
    bits: tuple[int, ...]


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
        return " ".join([str(self.total()), *(f"{s.name}:{s.family}:{s.entry.identity if s.entry else '-'}:{len(s.places)}" for s in self.sessions), "|",
                         *(f"{n}@{w.entry.identity}/{''.join(map(str, w.bits))}" for n, w in reversed(self.wishes.items()))])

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

    def clear(self, s: Held, bits: tuple[int, ...]) -> None:
        if s.entry and not self.renewed((s,), self.smaller(s, bits)):
            s.entry = None

    def relatives(self, s: Held) -> tuple[Held, ...]:
        """All of the family that have the same places, or none"""
        return tuple(t for t in self.sessions if t.family == s.family and (t.entry is None or t.entry is s.entry))

    def thrifty(self, s: Held, bits: tuple[int, ...]) -> None:
        if s.entry and not any(t is not s and t.entry is s.entry for t in self.sessions) and len(places := self.smaller(s, bits)) < len(s.places):
            if not self.renewed(self.relatives(s), places):
                fail("a smaller index has no room")

    def expire(self) -> None:
        """A wish is about an entry that its session has."""
        having = {s.name: s.entry for s in self.sessions}
        for name in [n for n, w in self.wishes.items() if having.get(n) is not w.entry]:
            del self.wishes[name]
            self.seen["wishes that end since the version was replaced"] += 1

    def settle(self, entry: Entry | None) -> str:
        """What came of it"""
        holders = [s for s in self.sessions if s.entry is entry]
        if entry is None or not holders:
            return "nobody has the version"
        asked = [self.wishes[s.name] for s in holders if s.name in self.wishes]
        if len(asked) < len(holders):
            return "somebody keeps the version"
        given = [entry.places - self.smaller(s, self.wishes[s.name].bits) for s in holders]
        all_give = frozenset.intersection(*given)
        longest = max((w.bits for w in asked), key=len)
        if any(longest[:len(w.bits)] != w.bits for w in asked):
            return "the parts lie apart, though they have common places" if all_give else "the parts lie apart"
        places = self.smaller(holders[0], longest)
        if entry.places - places != all_give:
            fail("the part that goes isn't what all give up")
        if not all_give:
            return "nothing would be given back"
        if not self.renewed(self.relatives(holders[0]), places):
            fail("a smaller index has no room")
        for s in holders:
            del self.wishes[s.name]
        return "given back, by several" if len(holders) > 1 else "given back, by one"

    def came(self, when: str, what: str) -> None:
        self.seen[f"{when}: {what}"] += 1

    def told(self, c: Command) -> str:
        if isinstance(c, Open):
            if len(self.sessions) >= self.history.slots:
                return "no slot"
            name = self.new_name()
            self.sessions.insert(0, Held(name, name, self.accounts[c.query], None))
            return f"new {self.sessions[0].name}"
        s = next((s for s in self.sessions if s.name == c.name), None)
        if s is None:
            return "no session"
        if isinstance(c, Fork) and len(self.sessions) >= self.history.slots:
            return "no slot"
        self.sessions.remove(s)
        forgotten = self.wishes.pop(s.name, None) if self.policy == "w" and isinstance(c, Lookup | Release | Clear) else None
        if forgotten and not isinstance(c, Clear):
            self.seen["wishes that end by a lookup" if isinstance(c, Lookup) else "wishes that end by a release"] += 1
        if isinstance(c, Release):
            if self.policy == "w" and s.entry:
                self.came("a release", self.settle(s.entry))
            return "released"
        self.sessions.insert(0, s)
        match c:
            case Lookup(_, number):
                reply = self.lookup(s, number)
                self.expire()
                return reply
            case Clear(_, bits):
                match self.policy:
                    case "o":
                        self.clear(s, bits)
                    case "t":
                        self.thrifty(s, bits)
                    case _ if s.entry:
                        self.wishes[s.name] = Asked(s.entry, bits)
                        self.came("a clear", self.settle(s.entry))
                    case _:
                        self.seen["a clear: the session has no index"] += 1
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
    for part in ("src", "clients", "ca33l"):
        shutil.copytree(HERE / part, place / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={place / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), f"{driver}.agda"], cwd=place / "ca33l",
                          capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{driver} is not compiled: {done.stdout}{done.stderr}")
    return Program(place / "out" / driver, place / "ca33l" / ".hpc")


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
    every = program.path.parent / "all.tix"
    lined: dict[str, list[str]] = {}
    said: dict[str, list[str]] = {}
    ends: dict[str, list[list[int]]] = {}
    given: dict[str, int] = {}
    for way in WAYS:
        lined[way], said[way], ends[way], given[way] = [], [], [], 0
        for h in asked:
            pool = Keeper(h, tuple(known[id(q)] for q in h.queries), way)
            lines, states, charges = list[str](), list[str](), list[int]()
            for c in h.commands:
                before = pool.total()
                lines.append(pool.told(c))
                states.append(pool.line())
                charges.append(pool.total())
                if charges[-1] > h.budget or len(pool.sessions) > h.slots or len(pool.wishes) > len(pool.sessions):
                    fail("the account passes its own limits")
                if isinstance(c, Clear | Release):
                    given[way] += max(0, before - charges[-1])
                if way == "w" and isinstance(c, Clear | Release | Fork) and charges[-1] > before:
                    fail(f"{c}: charged {before} before and {charges[-1]} after")
                if way == "w":
                    seen["wishes remembered, added up over all commands"] += len(pool.wishes)
                    seen["commands after which a wish is remembered"] += bool(pool.wishes)
            seen += pool.seen
            said[way].append("\n".join(lines))
            lined[way].append("\n".join(states))
            ends[way].append(charges)
    seen["histories"], seen["commands in them"] = len(asked), sum(len(h.commands) for h in asked)
    if said["o"] != said["t"] or said["o"] != said["w"]:
        fail("the words depend on the way")
    for way in WAYS:
        for demand, wanted in (("k", said[way]), ("c", lined[way])):
            for h, got, want in zip(asked, program.ask([h.text(way + demand) for h in asked], every), wanted, strict=True):
                if got != want:
                    fail(f"{h.text(way + demand)}: the program prints {got}; expected {want}")
    wrong = sum([line.split(" |")[0] for line in got.splitlines()] != [line.split(" |")[0] for line in want.splitlines()]
                for got, want in zip(program.ask([h.text("xc") for h in asked], every), lined["w"], strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not wrong or not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    beside = []
    for other in ("o", "t"):
        pairs = [(a, b) for mine, theirs in zip(ends["w"], ends[other], strict=True) for a, b in zip(mine, theirs, strict=True)]
        beside.append(f"remembered beside {WAYS[other]}: less is charged after {sum(a < b for a, b in pairs)} commands, more after {sum(a > b for a, b in pairs)}, the same after {sum(a == b for a, b in pairs)}")
    return ["compared, each history in each of the three ways: what is told; after each command the charge, each session's family, entry and places, and each wish.",
            *(f"{name}: {amount}" for name, amount in sorted(seen.items())),
            *(f"places given back by clears and releases, {name}: {given[way]}" for way, name in WAYS.items()),
            *beside,
            f"noticed: a wish that knows its session but not its version makes another pool in {wrong} histories",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger histories: a full tree over the last four of 64 keys, whose leaf number is made of the bits in the order of the draws. Every
# fourth leaf fails. An index for one number has 64 places.

SESSIONS: Final = (2, 32, 256)
COMMANDS: Final = 2048
WIDTH: Final = 64
DEMANDS: Final = {"k": "replies only", "r": "replies and charge"}
CHARGED: Final = "r"


@dataclass(frozen=True)
class Load:
    name: str
    kind: str
    engine: str
    history: History
    want: str

    @property
    def way(self) -> str:
        return f"{self.kind}, {DEMANDS[self.engine[1]]}"


def full(keys: tuple[int, ...], number: int = 0) -> Tree:
    if not keys:
        return Leaf(number if number % 4 else None)
    return Draw(keys[0], full(keys[1:], 2 * number), full(keys[1:], 2 * number + 1))


def winner(width: int, drawn: tuple[int, ...], k: int) -> str:
    """The k-th success, found by halving over the rows, whose winners are counted from the leaf numbers"""
    ends = [{key: end >> (len(drawn) - 1 - at) & 1 for at, key in enumerate(drawn)} for end in range(2 ** len(drawn)) if end % 4]

    def below(row: int) -> int:
        """How many successes stand before this row"""
        bits = [row >> (width - 1 - n) & 1 for n in range(width)]
        total, fitting = 0, ends
        for n, b in enumerate(bits):
            if b:
                total += sum(end.get(n, 0) == 0 for end in fitting) * 2 ** sum(m not in drawn for m in range(n + 1, width))
            fitting = [end for end in fitting if end.get(n, b) == b]
        return total

    low, high = 0, 2 ** width - 1
    # The last row that has no more than k successes before it
    while low < high:
        middle = (low + high + 1) // 2
        low, high = (middle, high) if below(middle) <= k else (low, middle - 1)
    row = f"{low:0{width}b}"
    number = int("".join(row[n] for n in drawn), 2)
    if number % 4 == 0:
        fail(f"number {k} isn't a success")
    return " ".join([row, str(number), *(f"{n}:{row[n]}" for n in drawn)])


def loads() -> Iterator[Load]:
    drawn = tuple(range(WIDTH - 1, WIDTH - 5, -1))
    query = Query(len(drawn), tuple(range(WIDTH)), (), full(drawn))
    number = 2 ** (WIDTH - 2)
    reply = winner(WIDTH, drawn, number) + ";"
    for size in SESSIONS:
        names = range(size)
        hot: tuple[Command, ...] = (Open(0), Lookup(0, number), *(Fork(0) for _ in names[1:]))
        born = ["new 0", reply, *(f"shared {n}" for n in names[1:])]
        clears: tuple[Command, ...] = tuple(Clear(n, ()) for n in names)
        roomy = 2 * size * WIDTH
        turns = COMMANDS // 4
        plans: list[tuple[str, int, tuple[Command, ...], list[str]]] = [
            # Everybody asks for a clear, and goes on.
            ("all ask for a clear, then 2,048 lookups", roomy, (*hot, *clears, *(Lookup(n % size, number) for n in range(COMMANDS))), [*born, *["cleared"] * size, *[reply] * COMMANDS]),
            # The others go after the clear. Then the same request is opened anew, with room for one index.
            ("one asks, the siblings go, and another family makes 2,048 lookups", WIDTH, (*hot, clears[0], *(Release(n) for n in names[1:]), Open(0), *[Lookup(size, number)] * COMMANDS),
             [*born, "cleared", *["released"] * (size - 1), f"new {size}", *[reply] * COMMANDS]),
            # All but the last ask in turn, again and again. There is always somebody who keeps the index.
            ("2,048 clears while a sibling keeps the index", roomy, (*hot, *(clears[n % (size - 1)] for n in range(COMMANDS))), [*born, *["cleared"] * COMMANDS]),
            # Each asks, and then looks up again. No wish lives long.
            ("1,024 times a clear and a lookup by the same session", roomy, (*hot, *(c for n in range(COMMANDS // 2) for c in (Clear(n % (size - 1), ()), Lookup(n % (size - 1), number)))), [*born, *["cleared", reply] * (COMMANDS // 2)]),
            # A sibling is made and goes, and what the first one gave up is wanted again at once. The other sessions have no index.
            ("512 times a fork, a clear, the fork goes, and a lookup", roomy,
             (*(Open(0) for _ in names[1:]), Lookup(0, number), *(c for n in range(turns) for c in (Fork(0), Clear(0, ()), Release(size - 1 + n), Lookup(0, number)))),
             [*(f"new {n}" for n in names[:-1]), reply, *(line for n in range(turns) for line in (f"shared {size - 1 + n}", "cleared", "released", reply))])]
        for title, budget, commands, lines in plans:
            for way, kind in WAYS.items():
                for demand in DEMANDS:
                    yield Load(f"{size} sessions: {title}", kind, way + demand, History(size, budget, (query,), commands), "\n".join(lines))


def parted(item: Load, text: str) -> tuple[str, list[int]]:
    """The replies, and the charges before them if they are told"""
    if item.engine[1] != CHARGED:
        return text, []
    pairs = [line.split(" ", 1) for line in text.splitlines()]
    return "\n".join(reply for _, reply in pairs), [int(charge) for charge, _ in pairs]


def remembered(program: Program, item: Load) -> int:
    """The most wishes after any command"""
    if not item.engine.startswith("w"):
        return 0
    return max(len(line.split(" |")[1].split()) for line in program.ask([item.history.text("wc")], program.path.parent / "one.tix")[0].splitlines())


def counted(program: Program) -> list[str]:
    lines = [f"{WIDTH} keys, 16 paths. What one history enters. Keepers: how often a session, or the end of the sessions, is met when the keepers of an index are counted. Names: how often a name",
             "is compared with one of those that ask. Wishes: how often a wish, or the end, is met. Paths: how often a path is looked at for a key's bit.",
             "history | way | met by keepers | names compared | wishes met | paths looked at | most remembered | most charged | charged at the end"]
    for item in loads():
        if item.engine[1] != CHARGED:
            continue
        answer, text = program.work(item.history.text(item.engine))
        replies, charges = parted(item, answer)
        if replies != item.want:
            fail(f"{item.name}, {item.way}: {replies}; expected {item.want}")
        if max(charges, default=0) > item.history.budget:
            fail(f"{item.name}, {item.way}: more is charged than the budget")
        index = program.functions(text, "CA27G.Index")
        wishes = program.functions(text, "CA33L.Wishes")
        paths = index["drawn"] + index["halved"] + program.functions(text, "CA25F.Select")["kept'45'one"]
        choosing = program.functions(text, "CA32L.Thrift")["keepers"]
        met = wishes["unless"] + wishes["askers"] + wishes["agreed"]
        if not paths or bool(choosing) == item.engine.startswith("o") or bool(met) != item.engine.startswith("w"):
            fail(f"{item.name}, {item.way}: a count is missing")
        lines.append(" | ".join([item.name, item.kind, *map(str, (choosing, program.functions(text, "CA29I.Pool")["among"], met, paths, remembered(program, item), max(charges), charges[-1]))]))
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
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want, engine.endswith(DEMANDS[CHARGED]))
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A1m -F0.1")
    print("history | way | histories | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = timed(program, requests, want, engine.endswith(DEMANDS[CHARGED]), "-G1", "-A1m", "-F0.1").live
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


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
