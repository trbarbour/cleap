#!/usr/bin/env python3
"""Step CA32K: CA31S's sessions in a map under their names, compiled. What is told, each row of the table, each session's family, entry and
places, and the size of the map after each command are compared with an account that lists the assignments, follows each one, and keeps a set
of places for each entry. It shares no code with the program. The nodes and sessions that are met are counted, for searches and for passes over
all sessions apart, and the program is timed beside CA31S's list on the same histories (doc/reports/REPORT-CA32K.md).
Run by hand; the study's check covers agda/clients/CA32K and agda/test/refused/CA32K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32k/run.py check'          answers, tables and work, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32k/run.py record'         the same, but write agda/ca32k/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32k/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca32k" / "recorded.txt"
# One request about one key with the answers 7 and 8, and what can be wrong around it
ONE: Final = "1 1 0 0 2 0 0 7 0 8"
MALFORMED: Final = ("k", "k 2", f"k 2 9 1 {ONE}", f"k 2 9 1 {ONE} 1", f"k 2 9 1 {ONE} 1 0 1", f"k 2 9 1 {ONE} 1 5 0", f"k 2 9 1 {ONE} 1 2 0", f"k 2 9 1 {ONE} 1 4 0 2 1",
                    f"k 2 9 1 {ONE} 1 0 0 7", f"x 2 9 1 {ONE} 1 0 0", "k 2 9 1 1 1 0 0 3 0 0")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32k: {message}")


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



def steps_to(name: int) -> str:
    """The binary digits of the name plus one, without the first one, from the last"""
    return f"{name + 1:b}"[:0:-1]


def by_name(state: str) -> str:
    """A line of the map, with its sessions by name"""
    count, nodes, *members = state.split(" ")
    return " ".join([count, nodes, *sorted(members, key=lambda m: int(m.split(":")[0]))])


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
class Keeper:
    """The pool of the account. The session that was used last comes first."""
    history: History
    accounts: tuple[Account, ...]
    sessions: list[Held] = field(default_factory=list)
    names: int = 0
    identities: int = 0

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

    def table(self) -> str:
        """The total, and for each entry its identity, how many sessions refer to it, and its places, the newest first"""
        rows = sorted(self.entries(), key=lambda e: -e.identity)
        return " ".join([str(self.total()), *(f"{e.identity}:{sum(s.entry is e for s in self.sessions)}:{len(e.places)}" for e in rows)])

    def line(self) -> str:
        """How many sessions there are, how many nodes the map must have, and the sessions by name"""
        # Each beginning of the way to a session is a node, and there is no other one.
        nodes = {way[:n] for way in map(steps_to, (s.name for s in self.sessions)) for n in range(len(way) + 1)}
        there = sorted(self.sessions, key=lambda s: s.name)
        return " ".join([str(len(there)), str(len(nodes)), *(f"{s.name}:{s.family}:{s.entry.identity if s.entry else '-'}:{len(s.places)}" for s in there)])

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
            # All of the family that have the same places, or none.
            self.renewed(tuple(t for t in self.sessions if t.family == s.family and (t.entry is None or t.entry is s.entry)), s.places | frozenset(way))
        return rows[number].text() + ";"

    def clear(self, s: Held, bits: tuple[int, ...]) -> None:
        if s.entry is None:
            return
        at: Spot = (0, ())
        above: list[Spot] = []
        places = s.places
        for bit in bits:
            if at not in places:
                break
            above.append(at)
            at = s.about.onward(at, bit)
        else:
            depth, taken = at
            places = frozenset(p for p in places if p[0] < depth or p[1][:len(taken)] != taken)
        if not self.renewed((s,), places | frozenset(above)):
            s.entry = None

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
        if isinstance(c, Release):
            return "released"
        self.sessions.insert(0, s)
        match c:
            case Lookup(_, number):
                return self.lookup(s, number)
            case Clear(_, bits):
                self.clear(s, bits)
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
    for part in ("src", "clients", "ca32k"):
        shutil.copytree(HERE / part, place / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={place / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), f"{driver}.agda"], cwd=place / "ca32k",
                          capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{driver} is not compiled: {done.stdout}{done.stderr}")
    return Program(place / "out" / driver, place / "ca32k" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def some_commands(rng: random.Random, accounts: tuple[Account, ...], slots: int, size: int) -> tuple[Command, ...]:
    """Mostly about sessions that are there, and now and then about a name that was released or that nobody has had"""
    commands: list[Command] = [Open(0)]
    names, there = 1, [0]
    most = max(len(a.rows) for a in accounts)
    while len(commands) < size:
        name = rng.choice(there) if there and rng.random() < .93 else rng.randrange(names + 2)
        match rng.choices(("open", "fork", "lookup", "release", "clear"), (2, 5, 14, 2, 1))[0]:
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
                commands.append(Clear(name, tuple(rng.randrange(2) for _ in range(rng.randrange(4)))))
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
    told, held, lined = list[str](), list[str](), list[str]()
    for h in asked:
        pool = Keeper(h, tuple(known[id(q)] for q in h.queries))
        lines, rows, states = list[str](), list[str](), list[str]()
        for c in h.commands:
            had = {s.name: s.entry for s in pool.sessions}
            before = pool.identities
            lines.append(pool.told(c))
            rows.append(pool.table())
            states.append(pool.line())
            if pool.total() > h.budget or len(pool.sessions) > h.slots:
                fail("the account passes its own limits")
            old = None if isinstance(c, Open) else had.pop(c.name, None)
            now = pool.sessions[0].entry if pool.sessions else None
            there = {s.entry.identity for s in pool.sessions if s.entry}
            match c:
                case Clear() if old:
                    seen["parts cleared of an entry that others keep"] += old.identity in there
                case Release() if old:
                    seen[f"releases of {'another' if old.identity in there else 'the last'} reference"] += 1
                case Lookup() if pool.identities > before:
                    served = [had[s.name] for s in pool.sessions[1:] if s.entry is now]
                    seen["longer indexes kept"] += 1
                    seen["  that other sessions get too, which had none"] += None in served
                    seen["  that other sessions get too, in place of the older one"] += any(e is not None for e in served)
                    seen["  whose older one goes stale"] += old is not None and old.identity not in there
                    seen["  while another session of the family keeps an index of its own"] += any(s.family == pool.sessions[0].family and s.entry is not now for s in pool.sessions)
                case Lookup(name) if lines[-1] == "no session":
                    seen["lookups of a name that was released"] += name < pool.names
                    seen["lookups of a name that was not given"] += name >= pool.names
                case Lookup(_, number) if not lines[-1].startswith("none"):
                    seen["growths that fail"] += any(spot not in pool.sessions[0].places for spot in pool.sessions[0].about.way(number))
                case _:
                    pass
        told.append("\n".join(lines))
        held.append("\n".join(rows))
        lined.append("\n".join(states))
        seen["histories"] += 1
        seen["commands in them"] += len(lines)
    for engine, wanted in (("k", told), ("p", held), ("m", lined), ("a", told), ("b", held)):
        for h, answer, want in zip(asked, program.ask([h.text(engine) for h in asked], every), wanted, strict=True):
            got = "\n".join(map(by_name, answer.splitlines())) if engine == "m" else answer
            if got != want:
                fail(f"{h.text(engine)}: the program prints {got}; expected {want}")
    wrong = sum(got != want for got, want in zip(program.ask([h.text("w") for h in asked], every), held, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not wrong or not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return ["compared, each history: what is told, by the sessions in a map and by CA31S's list; after each command the total and every row of the table, with its identity,",
            "references and places, by both; and for the map the number of sessions and nodes, and each session's family, entry and places.",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: a table in which a new row counts the session that asked is another one in {wrong} histories",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger histories: a full tree over the last four of eight keys, whose leaf number is made of the bits in the order of the draws. Every
# fourth leaf fails. The index is small, so what the slots cost is seen. There are as many lookups with each number of slots. In the
# end all sessions are released, so that the references of each row are used.

SLOTS: Final = (1, 32, 256, 1024, 4096)
LOOKUPS: Final = 2048
WIDTH: Final = 8
APART: Final = 8
PLAIN: Final = {"k": "map, replies only", "a": "list (CA31S), replies only"}
CHARGED: Final = {"r": "map, replies and charge", "e": "list (CA31S), replies and charge"}
WAYS: Final = {**PLAIN, **CHARGED}


@dataclass(frozen=True)
class Load:
    name: str
    engine: str
    history: History
    want: str

    @property
    def way(self) -> str:
        return WAYS[self.engine]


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
    known = [winner(WIDTH, drawn, k) + ";" for k in range(3 * 2 ** (WIDTH - 2))]
    for slots in SLOTS:
        names = range(slots)
        forks, born = tuple(Fork(0) for _ in names[1:]), [f"shared {n}" for n in names[1:]]
        numbers = tuple(n * 7 % len(known) for n in names)
        ends, ended = tuple(Release(n) for n in names), ["released"] * slots
        own, replies = tuple(Lookup(n % slots, numbers[n % slots]) for n in range(LOOKUPS)), [known[numbers[n % slots]] for n in range(LOOKUPS)]
        plans: list[tuple[str, tuple[Command, ...], list[str]]] = [
            ("each opened for itself", (*(Open(0) for _ in names), *own, *ends), [*(f"new {n}" for n in names), *replies, *ended])]
        if slots > 1:
            later = range(slots - 1, slots - 1 + LOOKUPS)
            plans += [
                ("cold forks", (Open(0), *forks, *own, *ends), ["new 0", *born, *replies, *ended]),
                ("hot forks", (Open(0), Lookup(0, 5), *forks, *own, *ends), ["new 0", known[5], *born, *replies, *ended]),
                ("hot forks that each clear all for themselves", (Open(0), Lookup(0, 5), *forks, *(Clear(n, ()) for n in names), *own, *ends), ["new 0", known[5], *born, *["cleared"] * slots, *replies, *ended]),
                ("hot, 2,048 times a fork and its release", (Open(0), Lookup(0, 5), *forks[1:], *(c for n in later for c in (Fork(0), Release(n)))),
                 ["new 0", known[5], *born[:-1], *(line for n in later for line in (f"shared {n}", "released"))])]
            # Of eight names one stays, so the names are far apart, and seven of eight were released.
            last = APART * (slots - 1)
            sparse = (Open(0), Lookup(0, 5), *(c for n in range(1, last + 1) for c in ((Fork(0), Release(n)) if n % APART else (Fork(0),))))
            born_apart = ["new 0", known[5], *(line for n in range(1, last + 1) for line in ((f"shared {n}", "released") if n % APART else (f"shared {n}",)))]
            plans += [
                ("hot, one name of eight stays", (*sparse, *(Lookup(APART * (n % slots), numbers[n % slots]) for n in range(LOOKUPS)), *(Release(APART * n) for n in names)),
                 [*born_apart, *replies, *ended]),
                ("hot, lookups of names that nobody has", (Open(0), Lookup(0, 5), *forks, *(Lookup(slots + n * n, 5) for n in range(LOOKUPS)), *ends),
                 ["new 0", known[5], *born, *["no session"] * LOOKUPS, *ended])]
        for kind, commands, lines in plans:
            for engine in WAYS:
                yield Load(f"{slots} slot{'s' * (slots > 1)}: {kind}", engine, History(slots, 2 * slots * WIDTH, (query,), commands), "\n".join(lines))


def parted(item: Load, text: str) -> tuple[str, list[int]]:
    """The replies, and the charges before them if the way tells them"""
    if item.engine not in CHARGED:
        return text, []
    pairs = [line.split(" ", 1) for line in text.splitlines()]
    return "\n".join(reply for _, reply in pairs), [int(charge) for charge, _ in pairs]


def counted(program: Program) -> list[str]:
    lines = [f"{WIDTH} keys, 16 paths, {LOOKUPS} lookups. What one history enters. Search: how often a node or a session, or an end, is met by a search for a name, and by",
             "a change under one name in the map. Passes: how often one is met when a longer index is handed to the family and its members are counted. The table is the same in both.",
             "history | way | met by searches | met by changes under one name | met by passes over all | most charged | charged at the end"]
    charged: dict[str, list[int]] = {}
    for item in loads():
        answer, text = program.work(item.history.text(item.engine))
        replies, charges = parted(item, answer)
        if replies != item.want:
            fail(f"{item.name}, {item.way}: {replies}; expected {item.want}")
        if charges and charged.setdefault(item.name, charges) != charges:
            fail(f"{item.name}: the map and the list charge different numbers of places")
        own, scan = program.functions(text, "CA32K.Index"), program.functions(text, "CA29I.Pool")["taken"]
        counted_by_scan = program.functions(text, "CA31S.Counted")["how'45'many"]
        searches = own["find"] + scan
        changes = own["put"] + own["drop"]
        # The list hands out by CA14C's `map`, which other parts use too, so `given` is counted: once for each session.
        handed = own["each"] or program.functions(text, "CA31L.Common")["given"]
        passes = handed + own["total"] + counted_by_scan
        if not searches or not passes:
            fail(f"{item.name}, {item.way}: a count is missing")
        lines.append(" | ".join([item.name, item.way, *map(str, (searches, changes, passes, max(charges, default="-"), charges[-1] if charges else "-"))]))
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
                sample = timed(program, requests, want, engine in CHARGED.values())
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A1m -F0.1")
    print("history | way | histories | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = timed(program, requests, want, engine in CHARGED.values(), "-G1", "-A1m", "-F0.1").live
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
