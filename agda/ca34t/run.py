#!/usr/bin/env python3
"""Step CA34T: many rows, asked for by number, in one text that has each place once and a reference for each number, compiled. Texts, what
another process reads for each number, and what it says to changed texts are compared with an account in Python that has its own writer
and strict reader. What the program does is counted, and writing and reading are timed against CA33T's text, for different numbers, for many
repeats, and for the first row alone (doc/reports/REPORT-CA34T.md). Run by hand; the study's check covers agda/clients/CA34T and
agda/test/refused/CA34T only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34t/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34t/run.py record'         the same, but write agda/ca34t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34t/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34t" / "recorded.txt"

type Keys = tuple[str, ...]


# What this account uses of CA33T's, CA33I's and CA32I's, and its types. They are loaded by their paths, so mypy can't see them there.

class Plan(Protocol):
    pass


class Request(Protocol):
    @property
    def fuel(self) -> int: ...
    @property
    def given(self) -> tuple[tuple[str, int], ...]: ...
    @property
    def plan(self) -> Plan: ...


class Spot(Protocol):
    pass


class Bundle(Protocol):
    pass


class Row(Protocol):
    text: str


class Caller(Protocol):
    @property
    def request(self) -> Request: ...
    def on_from(self, z: Spot, k: int) -> str: ...


class Asked(Protocol):
    @property
    def keys(self) -> Keys: ...


class Case(Protocol):
    @property
    def caller(self) -> Caller: ...
    @property
    def ask(self) -> Asked: ...


class Strict(Protocol):
    numbers: list[int]
    at: int

    def one(self, below: int | None = None) -> int: ...
    def many[T](self, read: Callable[[], T]) -> tuple[T, ...]: ...
    def bit(self) -> int: ...
    def pair(self) -> tuple[str, int]: ...
    def plan(self) -> Plan: ...


class Rule(Protocol):
    def numbers(self) -> str: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca33t_run", HERE / "ca33t" / "run.py")
assert _spec and _spec.loader
before = importlib.util.module_from_spec(_spec)
sys.modules["ca33t_run"] = before
_spec.loader.exec_module(before)
saving = before.saving

asking: Callable[[Request], str] = before.asking
rows: Callable[[Request, Keys], list[Row]] = before.rows
follow: Callable[[Request, dict[str, int]], Row | None] = before.follow
names_of: Callable[[Plan], list[str]] = before.names_of
requested: Callable[[int, tuple[tuple[str, int], ...], Plan], Request] = before.requested
spot_of: Callable[[str], Spot] = before.spot_of
a_spot: Callable[[tuple[tuple[str, int], ...], tuple[int, ...]], Spot] = before.sharing.Spot
bundle: Callable[[int, Request, tuple[Spot, ...]], Bundle] = before.bundle
bundle_text: Callable[[Bundle], str] = before.text
caller_of: Callable[[Request], Caller] = before.caller_of
cases_of: Callable[[random.Random], Iterator[Case]] = before.cases_of
keys_text: Callable[[Keys], str] = before.keys_text
numbers_text: Callable[[tuple[int, ...]], str] = before.numbers_text
tree: Callable[[int, int], Plan] = before.tree
rule: Callable[[int, int, int, int], Rule] = before.Rule
once: Callable[..., tuple[float, dict[str, str]]] = before.once
altered: Callable[[random.Random, Plan], Plan] = saving.altered
strict: Callable[[str], Strict] = saving.Strict
size: Callable[[Plan], int] = saving.size

BEFORE: Final[int] = before.VERSION
VERSION: Final = 3


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34t: {message}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca34t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca34t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = saving.plans.earlier.Program(root / "out" / "Main", root / "ca34t" / ".hpc")
    return made


# ---------------------------------------------------------------------------------------------------------------------
# The format, apart from the Agda sources

@dataclass(frozen=True)
class Shared:
    version: int
    request: Request
    spots: tuple[Spot, ...]
    references: tuple[int | None, ...]


def shared(r: Request, found: Iterable[Spot | None]) -> Shared:
    """Places in the order of their first numbers"""
    at: dict[Spot, int] = {}
    references = tuple(None if z is None else at.setdefault(z, len(at)) for z in found)
    return Shared(VERSION, r, tuple(at), references)


def text(s: Shared, amount: int | None = None) -> str:
    """`amount` instead of the right number of references"""
    behind = [len(s.references) if amount is None else amount, *(0 if i is None else i + 1 for i in s.references)]
    return bundle_text(bundle(s.version, s.request, s.spots)) + "".join(f"{n}." for n in behind)


def read(source: str) -> Shared | None:
    try:
        s = strict(source)
        version, nodes, plan, fuel = s.one(), s.one(), s.plan(), s.one()
        given = s.many(s.pair)
        spots = s.many(lambda: a_spot(s.many(s.pair), s.many(s.bit)))
        references = s.many(lambda: s.one() - 1)
    except saving.Malformed:
        return None
    if nodes != size(plan) or s.at != len(s.numbers):
        return None
    return Shared(version, requested(fuel, given, plan), spots, tuple(None if i < 0 else i for i in references))


def told(caller: Caller, s: Shared | None, k: int) -> str:
    """What another process says for each number"""
    r = caller.request
    if s is None:
        return "malformed"
    if s.version != VERSION:
        return "other version"
    if s.request.plan != r.plan:
        return "other plan"
    if (s.request.fuel, s.request.given) != (r.fuel, r.given):
        return "other run"
    for i in s.references:
        if i is not None and i >= len(s.spots):
            return f"no place {i}"
    return "".join("-;" if i is None else caller.on_from(s.spots[i], k).replace("-;", "?;") for i in s.references)


def changes(rng: random.Random, caller: Caller, s: Shared) -> Iterator[tuple[str, Caller, str]]:
    """A caller, and a text that was changed or that is another caller's"""
    t, r, amount = text(s), s.request, len(s.references)
    at, digit = rng.randrange(len(t)), rng.choice("0123456789.")
    yield "cut off", caller, t[:at]
    yield "one symbol changed", caller, t[:at] + digit + t[at + 1:]
    yield "one symbol more", caller, t[:at] + digit + t[at:]
    yield "something behind", caller, t + digit
    yield "the number of references one larger", caller, text(s, amount + 1)
    yield "one reference more, to the place behind the last", caller, text(replace(s, references=(*s.references, len(s.spots))))
    if amount:
        x = rng.randrange(amount)
        yield "the number of references one smaller", caller, text(s, amount - 1)
        yield "a reference changed to one far behind the places", caller, text(replace(s, references=(*s.references[:x], len(s.spots) + rng.randrange(10 ** 9), *s.references[x + 1:])))
        yield "a reference changed to a miss", caller, text(replace(s, references=(*s.references[:x], None, *s.references[x + 1:])))
    if s.spots:
        yield "the last place left out, and its references kept", caller, text(replace(s, spots=s.spots[:-1]))
        if amount:
            yield "a reference changed to any place", caller, text(replace(s, references=(*s.references[:x], rng.randrange(len(s.spots)), *s.references[x + 1:])))
    yield "a place more, without a reference", caller, text(replace(s, spots=(*s.spots, *(s.spots[:1] or (a_spot((), ()),)))))
    yield "another version", caller, text(replace(s, version=rng.choice((1, 2, 4))))
    yield "another fuel", caller, text(replace(s, request=requested(r.fuel + rng.choice((1, 10 ** 9)), r.given, r.plan)))
    yield "another first decision", caller, text(replace(s, request=requested(r.fuel, (("11111", 1), *r.given), r.plan)))
    yield "another plan", caller_of(requested(r.fuel, r.given, altered(rng, r.plan))), t
    yield "CA33T's text for the same numbers", caller, bundle_text(bundle(BEFORE, r, tuple(s.spots[i] for i in s.references if i is not None)))


ALWAYS: Final = {"cut off": {"malformed"}, "something behind": {"malformed"}, "the number of references one larger": {"malformed"}, "the number of references one smaller": {"malformed"},
                 "one reference more, to the place behind the last": {"a reference to no place"}, "a reference changed to one far behind the places": {"a reference to no place"},
                 "a reference changed to a miss": {"accepted"}, "the last place left out, and its references kept": {"a reference to no place"}, "a reference changed to any place": {"accepted"},
                 "a place more, without a reference": {"accepted"}, "another version": {"other version"}, "another fuel": {"other run"}, "another first decision": {"other run"}, "another plan": {"other plan"},
                 "CA33T's text for the same numbers": {"malformed"}}


def line(engine: str, way: Rule, keys: Keys, numbers: tuple[int, ...], r: Request) -> str:
    return f"{engine} {way.numbers()} {keys_text(keys)} {numbers_text(numbers)} {asking(r)}"


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    rng = random.Random(3440)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()

    def same(requests: list[str], want: Sequence[str]) -> None:
        """Each call is one new process."""
        for request, w, got in zip(requests, want, program.ask(requests, every), strict=True):
            if got.strip() != w:
                fail(f"{request}: the program prints {got!r}; expected {w!r}")

    asked: list[tuple[Case, tuple[int, ...], Shared]] = []
    for c in cases_of(rng):
        r = c.caller.request
        found = rows(r, c.ask.keys)
        pool = [rng.randrange(len(found) + 2) for _ in range(rng.randrange(1, 7))]
        numbers = tuple(rng.choice(pool) for _ in range(rng.randrange(12)))
        s = shared(r, (spot_of(found[n].text) if n < len(found) else None for n in numbers))
        there = {n for n in numbers if n < len(found)}
        asked.append((c, numbers, s))
        seen["requests"] += 1
        seen["  without a place"] += not s.spots
        seen["  with a repeat"] += len(there) < sum(i is not None for i in s.references)
        seen["  with two numbers for one place"] += len(s.spots) < len(there)
        seen["  with a miss in front of a row"] += any(i is None and any(j is not None for j in s.references[at:]) for at, i in enumerate(s.references))
        seen["numbers"] += len(numbers)
        seen["  without a row"] += s.references.count(None)
        seen["places written"] += len(s.spots)
        seen["places that CA33T writes for them"] += sum(i is not None for i in s.references)
    texts = [text(s) for _, _, s in asked]
    # Each request with two rules. The text is the same.
    for _ in range(2):
        same([line("w", rule(rng.choice((1, 2, 3, 9)), rng.choice((0, 1, 2, 9)), rng.randrange(4), rng.randrange(4)), c.ask.keys, n, c.caller.request) for c, n, _ in asked], texts)
    # Another process: the first row of each number, and three and all answers. The first number alone.
    for k in (1, 3, 1000):
        want = [told(c.caller, s, k) for c, _, s in asked]
        same([f"v {k}. {asking(c.caller.request)} {t}" for (c, _, _), t in zip(asked, texts, strict=True)], want)
        same([f"x {k}. {asking(c.caller.request)} {t}" for (c, _, _), t in zip(asked, texts, strict=True)], [w[:w.index(";") + 1] if w else "" for w in want])
    # CA33T's text and its places, read by CA33I's way, say the same for each number.
    way = rule(4, 1, 1, 1)
    old_texts = program.ask([line("t", way, c.ask.keys, n, c.caller.request) for c, n, _ in asked], every)
    old_places = program.ask([line("l", way, c.ask.keys, n, c.caller.request) for c, n, _ in asked], every)
    states = program.ask([f"m 1000. {asking(c.caller.request)} {t.strip()}" for (c, _, _), t in zip(asked, old_texts, strict=True)], every)
    for (c, _, s), at, found_there in zip(asked, old_places, states, strict=True):
        each = found_there.strip().split(";")
        if "".join("-;" if i == "-" else f"{each[int(i)]};" for i in at.split()) != told(c.caller, s, 1000):
            fail(f"CA33T's text for {asking(c.caller.request)} says something else")
    # Changed texts
    changed = [x for c, _, s in asked for x in changes(rng, c.caller, s)]
    judged = [told(caller, read(t), 3) for _, caller, t in changed]
    same([f"v 3. {asking(caller.request)} {t}" for _, caller, t in changed], judged)
    ends: dict[str, Counter[str]] = {}
    for (what, _, _), end in zip(changed, judged, strict=True):
        kind = "a reference to no place" if end.startswith("no place") else end if end in ("malformed", "other version", "other plan", "other run") else "accepted, a place isn't the request's" if "?" in end else "accepted"
        ends.setdefault(what, Counter())[kind] += 1
    for what, kinds in ALWAYS.items():
        if not set(ends[what]) <= kinds:
            fail(f"{what}: {ends[what]}")
    theirs = Counter(got.strip() for got in program.ask([f"m 1. {asking(c.caller.request)} {t}" for (c, _, _), t in zip(asked, texts, strict=True)], every))
    if set(theirs) != {"malformed"}:
        fail(f"CA33I's reader takes a text of this step: {theirs}")
    first = asking(asked[0][0].caller.request)
    malformed = ["w", "v", "x", f"w 0. 0. 0. 0. 0. 0. {first} 1.", f"w 0. 0. 0. 1. 0. {first}", f"v {first} {first}", "x 1. 1. 1.", f"v 1. {first}", f"y 1. {first} {first}"]
    if refused := [got for got in program.ask(malformed, every) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} requests with keys and numbers of rows. The text with two rules each, and what a new process reads from it for each number and for the first alone: 1, 3 and all answers.",
            "CA33T's text for the same numbers, with its places, says the same for each number", *(f"{name}: {amount}" for name, amount in seen.items()),
            f"changed texts: {len(changed)}, each judged by the account's own strict reader", *(f"  {what}: " + ", ".join(f"{end} {n}" for end, n in sorted(c.items())) for what, c in ends.items()),
            f"this step's texts with CA33I's reader: malformed {theirs['malformed']}", f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Many rows of larger plans, with 64 equal bits in front of each name

WAY: Final = rule(16, 2, 3, 2)
LONG: Final = 8


@dataclass(frozen=True)
class Load:
    name: str
    caller: Caller
    keys: Keys
    numbers: tuple[int, ...]

    def found(self) -> list[Spot | None]:
        """No plan here has a guard, so row number n has the bits of n."""
        made: dict[int, Spot | None] = {}
        amount = len(self.keys)

        def one(n: int) -> Spot | None:
            row = follow(self.caller.request, dict(zip(self.keys, map(int, f"{n:0{amount}b}"), strict=True))) if n < 2 ** amount else None
            return None if row is None else spot_of(row.text)

        for n in self.numbers:
            if n not in made:
                made[n] = one(n)
        return [made[n] for n in self.numbers]


def loads() -> Iterator[Load]:
    rng = random.Random(3441)
    for depth in (5, 7):
        plan = tree(1, depth)
        caller = caller_of(requested(1000, (), plan))
        keys = tuple(names_of(plan)[::-1])
        whole = 2 ** len(keys)
        at = f"{2 ** depth} blocks"
        amounts = (256,) if depth == 5 else (256, 1024)
        for amount in amounts:
            yield Load(f"{at}, {amount} numbers, all different", caller, keys, tuple(rng.sample(range(whole), amount)))
        for different in (64, 16, 1):
            pool = rng.sample(range(whole), different)
            yield Load(f"{at}, 256 numbers from {different}", caller, keys, tuple(pool[i % different] for i in rng.sample(range(256), 256)))
        yield Load(f"{at}, 256 numbers from 40, 8 of them without a row", caller, keys, tuple(rng.choices([*rng.sample(range(whole), 32), *range(whole, whole + 8)], k=256)))


@dataclass(frozen=True)
class Run:
    load: Load
    way: str
    line: str
    want: str


def runs() -> Iterator[Run]:
    for x in loads():
        r = x.caller.request
        s = shared(r, x.found())
        there = [s.spots[i] for i in s.references if i is not None]
        old, new = bundle_text(bundle(BEFORE, r, tuple(there))), text(s)
        yield Run(x, "write, CA33T", line("t", WAY, x.keys, x.numbers, r), old)
        yield Run(x, "write, each place once", line("w", WAY, x.keys, x.numbers, r), new)
        for k, what in ((1, "the first row of each"), (LONG, f"{LONG} rows from each")):
            yield Run(x, f"{what}, CA33T", f"m {k}. {asking(r)} {old}", "".join(x.caller.on_from(z, k) for z in there))
            yield Run(x, f"{what}, each place once", f"v {k}. {asking(r)} {new}", told(x.caller, s, k))
        yield Run(x, "the first row of the first alone, CA33T", f"f 1. {asking(r)} {old}", x.caller.on_from(there[0], 1))
        yield Run(x, "the first row of the first alone, each place once", f"x 1. {asking(r)} {new}", "-;" if s.references[0] is None else x.caller.on_from(s.spots[s.references[0]], 1))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: places compared to find repeats (without) and references (position), bits compared for that (sameID), steps to a place (at), places made again (back), digits read",
             "request | places | symbols of the text | way | without | position | sameID | at | back | digits read"]
    for run in runs():
        answer, ticks = program.work(run.line)
        if answer.strip() != run.want:
            fail(f"{run.load.name}, {run.way}: {answer[:2000]}; expected {run.want[:2000]}")
        mine = program.functions(ticks, "CA34T.Once")
        back = program.functions(ticks, "CA31I.Place").get("back", 0)
        bits = program.functions(ticks, "Kics.Runtime").get("sameID", 0)
        read_digits = program.functions(ticks, "CA22B.Text").get("read'45'digit", 0)
        amount = len(run.want) if run.way.startswith("write") else len(run.line.split(" ")[-1])
        places = len({n for n, z in zip(run.load.numbers, run.load.found(), strict=True) if z is not None})
        lines.append(f"{run.load.name} | {places} | {amount} | {run.way} | {mine.get('without', 0)} | {mine.get('position', 0)} | {bits} | {mine.get('at', 0)} | {back} | {read_digits}")
    # The fuel is compared in one step.
    r = requested(10 ** 9, (), tree(1, 1))
    caller = caller_of(r)
    s = shared(r, (spot_of(row.text) for row in rows(r, tuple(names_of(tree(1, 1))))[:3]))
    answer, ticks = program.work(f"v 1. {asking(r)} {text(s)}")
    if answer.strip() != told(caller, s, 1):
        fail(f"with a fuel of 10^9: {answer}")
    lines.append(f"a text with the fuel 10^9 is read; units compared: {program.functions(ticks, 'CA31I.Place').get(chr(39).join(('same', '45', 'nat')), 0)}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------

LIMIT: Final = 120.0


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan = [("start and stop", "-", "", ""), *((run.load.name, run.way, run.line, run.want) for run in runs())]
    taken: list[list[float]] = [[] for _ in plan]
    print(f"processors {os.cpu_count()}, load before {os.getloadavg()[0]:.2f}")
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms"])
        for turn in range(rounds + 1):
            for at in random.Random(turn).sample(range(len(plan)), len(plan)):
                name, way, request, want = plan[at]
                elapsed, _ = once(program, request, want)
                if turn:
                    taken[at].append(elapsed)
                    table.writerow([turn, name, way, f"{elapsed:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap 3 GB; -rtsopts; one warm-up, then {rounds} rounds, the order mixed; none stopped or skipped")
    print("elapsed: the whole process, with reading the request; allocated and live: one more run with -A64k -G1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for (name, way, request, want), times in zip(plan, taken, strict=True):
        _, seen = once(program, request, want, "-A64k", "-G1")
        print(f"{name} | {way} | {statistics.median(times):.1f} ({min(times):.1f}-{max(times):.1f}) | {int(seen['bytes allocated']) / 1e6:.1f} | {int(seen['max_bytes_used']) / 1e6:.2f}")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
