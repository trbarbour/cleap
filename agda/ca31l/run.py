#!/usr/bin/env python3
"""Step CA31L: sessions that were forked from one request share a common index, compiled. What is told, and every session's family, entry and
places after each command, is compared with an account that lists the assignments, follows each one, and keeps a set of places for each entry,
each with a number for its copy in memory. It shares no code with the program. The places in memory are counted, and the program is timed beside
CA30K's, where each session has a longer index for itself (doc/reports/REPORT-CA31L.md).
Run by hand; the study's check covers agda/clients/CA31L and agda/test/refused/CA31L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31l/run.py check'          answers, places and memory, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31l/run.py record'         the same, but write agda/ca31l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31l/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The memory is that of one copy in a compact region, made by the second driver (Held.agda). The work is counted by GHC (`-fhpc`). The
program that is timed is built apart. The Agda sources and the code that Agda generates are not changed. Needs `agda` of the study's pin on the
PATH, and works on a copy.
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
RECORDED: Final = HERE / "ca31l" / "recorded.txt"
# One request about one key with the answers 7 and 8, and what can be wrong around it
ONE: Final = "1 1 0 0 2 0 0 7 0 8"
MALFORMED: Final = ("k", "k 2", f"k 2 9 1 {ONE}", f"k 2 9 1 {ONE} 1", f"k 2 9 1 {ONE} 1 0 1", f"k 2 9 1 {ONE} 1 5 0", f"k 2 9 1 {ONE} 1 2 0", f"k 2 9 1 {ONE} 1 4 0 2 1",
                    f"k 2 9 1 {ONE} 1 0 0 7", f"x 2 9 1 {ONE} 1 0 0", "k 2 9 1 1 1 0 0 3 0 0")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31l: {message}")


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
    """The places that sessions refer to, each with the number of the copy in memory, and its identity. No entry is ever changed."""
    identity: int
    places: dict[Spot, int]


@dataclass
class Held:
    """A session: its name, the session that its family began with, its request, and what it refers to"""
    name: int
    family: int
    about: Account
    entry: Entry | None

    @property
    def places(self) -> dict[Spot, int]:
        return self.entry.places if self.entry else {}


@dataclass
class Keeper:
    """The pool of the account. The session that was used last comes first."""
    history: History
    accounts: tuple[Account, ...]
    sessions: list[Held] = field(default_factory=list)
    names: int = 0
    copies: int = 0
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

    def copy(self) -> int:
        self.copies += 1
        return self.copies

    def new_name(self) -> int:
        self.names += 1
        return self.names - 1

    def line(self) -> str:
        return " ".join([str(self.total()), *(f"{s.name}:{s.family}:{s.entry.identity if s.entry else '-'}:{len(s.places)}" for s in self.sessions)])

    def renewed(self, who: tuple[Held, ...], places: dict[Spot, int]) -> bool:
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
            # All of the family that have the same places, or none. The way down is made anew.
            self.renewed(tuple(t for t in self.sessions if t.family == s.family and (t.entry is None or t.entry is s.entry)), s.places | {spot: self.copy() for spot in way})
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
            places = {p: c for p, c in places.items() if p[0] < depth or p[1][:len(taken)] != taken}
        if not self.renewed((s,), places | {spot: self.copy() for spot in above}):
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

    def in_memory(self) -> int:
        return len({copy for s in self.sessions for copy in s.places.values()})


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
    for part in ("src", "clients", "ca31l"):
        shutil.copytree(HERE / part, place / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={place / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), f"{driver}.agda"], cwd=place / "ca31l",
                          capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{driver} is not compiled: {done.stdout}{done.stderr}")
    return Program(place / "out" / driver, place / "ca31l" / ".hpc")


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


def compared(program: Program, memory: Program) -> list[str]:
    rng = random.Random(32)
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
    told, held, copies = list[str](), list[str](), list[int]()
    for h in asked:
        pool = Keeper(h, tuple(known[id(q)] for q in h.queries))
        lines: list[str] = []
        states: list[str] = []
        for c in h.commands:
            before, had = pool.identities, {s.name: s.entry for s in pool.sessions}
            lines.append(pool.told(c))
            states.append(pool.line())
            if pool.total() > h.budget or len(pool.sessions) > h.slots:
                fail("the account passes its own limits")
            if isinstance(c, Lookup) and pool.identities > before:
                first, *rest = pool.sessions
                seen["longer indexes kept"] += 1
                seen["  other sessions that they serve, which had none"] += sum(s.entry is first.entry and had[s.name] is None for s in rest)
                seen["  other sessions that they serve, which had the older one"] += sum(s.entry is first.entry and had[s.name] is not None for s in rest)
                seen["  sessions of the family that keep another index"] += sum(s.entry is not first.entry and s.family == first.family for s in rest)
                seen["  sessions of other families about the same request, which keep theirs"] += sum(s.family != first.family and s.about is first.about for s in rest)
        told.append("\n".join(lines))
        held.append("\n".join(states))
        copies.append(pool.in_memory())
        seen["histories"] += 1
        seen["commands in them"] += len(lines)
        seen["places charged at the end"] += pool.total()
        seen["places in memory at the end"] += copies[-1]
    for engine, wanted in (("k", told), ("p", held), ("a", told)):
        for h, got, want in zip(asked, program.ask([h.text(engine) for h in asked], every), wanted, strict=True):
            if got != want:
                fail(f"{h.text(engine)}: the program prints {got}; expected {want}")
    for h, got, count in zip(asked, memory.ask([h.text("k") for h in asked], every), copies, strict=True):
        if int(got.split()[0]) != count:
            fail(f"{h.text('k')}: {got.split()[0]} places in memory; expected {count}")
    seen["places that CA30K charges at the end"] = sum(int(got.splitlines()[-1].split()[0]) for got in program.ask([h.text("c") for h in asked], every))
    wrong = sum(got != want for got, want in zip(program.ask([h.text("w") for h in asked], every), held, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not wrong or not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return ["compared, each history: what is told, by the pool of families and by CA30K's; after each command the charge, and each session's family, entry and places;",
            "and the distinct places in memory at the end.",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: a room that isn't counted for the others' entries leads to another pool in {wrong} histories",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a full tree over some keys. Its leaf number is made of the bits in the order of the draws, and every fourth leaf
# fails. 32 sessions, and 64 numbers after the forks.

SESSIONS: Final = 32
WAYS: Final = {"k": "families", "a": "CA30K"}
CHARGES: Final = {"k": "p", "a": "c"}


@dataclass(frozen=True)
class Load:
    name: str
    engine: str
    history: History
    want: str

    @property
    def way(self) -> str:
        return f"budget {self.history.budget}, {WAYS[self.engine]}"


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
    for width, drawn, title in ((256, tuple(range(255, 251, -1)), "last keys drawn"), (256, tuple(range(4)), "first keys drawn")):
        query = Query(len(drawn), tuple(range(width)), (), full(drawn))
        total = 3 * 2 ** (width - 2)
        middle = total // 3
        far = tuple(total * n // SESSIONS + n for n in range(SESSIONS))
        known = {k: winner(width, drawn, k) + ";" for k in (middle, *far)}
        reply = known[middle]
        forks = tuple(Fork(0) for _ in range(SESSIONS - 1))
        born = ["new 0", *(f"shared {n}" for n in range(1, SESSIONS))]
        round_ = tuple(Lookup(n, middle) for n in range(SESSIONS))
        own = tuple(Lookup(n, far[n]) for n in range(SESSIONS))
        replies = [known[k] for k in far]
        plans: tuple[tuple[str, tuple[Command, ...], list[str]], ...] = (
            ("one number, then forks that ask it twice", (Open(0), Lookup(0, middle), *forks, *round_, *round_), ["new 0", reply, *born[1:], *[reply] * 64]),
            ("one number, then forks that ask one of their own twice", (Open(0), Lookup(0, middle), *forks, *own, *own), ["new 0", reply, *born[1:], *replies, *replies]),
            ("cold forks that ask the same twice", (Open(0), *forks, *round_, *round_), [*born, *[reply] * 64]),
            ("cold forks that ask one of their own twice", (Open(0), *forks, *own, *own), [*born, *replies, *replies]),
            ("the same request opened 32 times, the same number twice", (*[Open(0)] * SESSIONS, *round_, *round_), [*(f"new {n}" for n in range(SESSIONS)), *[reply] * 64]))
        for kind, commands, lines in plans:
            for budget in (width, 8 * width, 64 * width):
                for engine in "ka":
                    yield Load(f"{title}: {kind}", engine, History(SESSIONS, budget, (query,), commands), "\n".join(lines))


def counted(program: Program, memory: Program) -> list[str]:
    lines = ["256 keys, 16 paths, 32 sessions, 64 numbers after the forks. What one history enters: paths looked at for a key's bit (is it drawn, a path halved, one side",
             "taken); then the most places that are charged after a command; and for the last pool: places charged, distinct places in memory, distinct objects, and their",
             "size in kB, request and paths included",
             "history | way | paths looked at | most charged | charged at the end | in memory | objects | kB"]
    for item in loads():
        answer, text = program.work(item.history.text(item.engine))
        if answer != item.want:
            fail(f"{item.name}, {item.way}: {answer}; expected {item.want}")
        index = program.functions(text, "CA27G.Index")
        paths = index["drawn"] + index["halved"] + program.functions(text, "CA25F.Select")["kept'45'one"]
        held = [int(line.split()[0]) for line in program.work(item.history.text(CHARGES[item.engine]))[0].splitlines()]
        places, objects, size = map(int, memory.ask([item.history.text(item.engine)], memory.path.parent / "one.tix")[0].split())
        if max(held) > item.history.budget or places > held[-1]:
            fail(f"{item.name}, {item.way}: {places} places in memory, {held[-1]} charged, {max(held)} at most")
        lines.append(" | ".join([item.name, item.way, *map(str, (paths, max(held), held[-1], places, objects)), f"{size / 1000:.0f}"]))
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


def timed(program: Path, requests: list[str], want: str, *options: str) -> Sample:
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{HEAP}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input="\n".join(requests),
                              capture_output=True, text=True, timeout=LIMIT)
        if done.returncode != 0 or done.stdout != want:
            fail(f"{requests[0]}: the timed program stopped or prints something else: {done.stderr}")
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
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("history | way | histories | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = timed(program, requests, want, "-G1", "-A64k", "-F0.1").live
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program, memory = built(Path(name), "Main", "-fhpc"), built(Path(name), "Held")
                report = "\n".join([*compared(program, memory), *counted(program, memory)]) + "\n"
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
