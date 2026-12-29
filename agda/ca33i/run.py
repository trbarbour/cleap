#!/usr/bin/env python3
"""Step CA33I: several places of one request in one text, compiled. One process writes the text for rows that are asked for by number, and
another one goes on from each place. Texts, answers and refusals are compared with an account that has its own writer and its own
strict reader of the format. What the program does is counted, and the text is timed against single texts and against asking for the
rows again (doc/reports/REPORT-CA33I.md). Run by hand; the study's check covers agda/clients/CA33I and agda/test/refused/CA33I only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33i/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33i/run.py record'    the same, but write agda/ca33i/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33i/run.py time'      write agda/ca33i/times.txt and raw.csv; needs an idle machine

The plans, their rows and the places in the order of the search are those of agda/ca32t/run.py and what it loads. Needs `agda` of the
study's pin on the PATH, and works on a copy.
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
import time
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca33i"
ROUNDS: Final = 7
REPEATED: Final = 5
VERSION: Final = 2                                   # CA32I's single texts have 1.

type Route = tuple[tuple[str, int], ...]
type Keys = tuple[str, ...]


# What this account uses of CA32I's and CA32T's, and its types. They load others by their paths, so mypy can't see them there.

class Plan(Protocol):
    pass


class Request(Protocol):
    @property
    def fuel(self) -> int: ...
    @property
    def given(self) -> Route: ...                    # the newest first
    @property
    def plan(self) -> Plan: ...


class Place(Protocol):
    choices: Route
    row: tuple[int, ...]                             # the last bit first


class Row(Protocol):
    answer: str
    text: str


class Single(Protocol):
    choices: Route
    row: tuple[int, ...]


class Asked(Protocol):
    keys: Keys

    def line(self, engine: str, *more: str) -> str: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca32t_run", HERE / "ca32t" / "run.py")
assert _spec and _spec.loader
telling = importlib.util.module_from_spec(_spec)
sys.modules["ca32t_run"] = telling
_spec.loader.exec_module(telling)
saving = telling.saving

asking: Callable[[Request], str] = telling.asking
every_place: Callable[[Request], list[Place]] = telling.every_place
printed: Callable[[list[Place], int, int], str] = telling.printed
text_of: Callable[[Request, Route, tuple[int, ...]], str] = telling.text_of
requested: Callable[[int, Route, Plan], Request] = telling.requested
rows: Callable[[Request, Keys], list[Row]] = telling.rows
follow: Callable[[Request, dict[str, int]], Row | None] = telling.follow
some_keys: Callable[[random.Random, Request], Iterator[tuple[str, Keys]]] = telling.some_keys
names_of: Callable[[Plan], list[str]] = telling.names_of
small: Callable[[], Iterator[Request]] = saving.small
altered: Callable[[random.Random, Plan], Plan] = saving.altered
read_single: Callable[[str], Single | None] = saving.read


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33i: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The format: the account's own writer and strict reader

@dataclass(frozen=True)
class Spot:
    choices: Route
    row: tuple[int, ...]


@dataclass(frozen=True)
class Bundle:
    version: int
    request: Request
    spots: tuple[Spot, ...]


def spot_of(single: str) -> Spot:
    s = read_single(single)
    assert s
    return Spot(s.choices, s.row)


def numbers_of(b: Bundle, amount: int | None = None) -> list[int]:
    """`amount` instead of the right number of places"""
    spots = [n for z in b.spots for n in (*saving.decided(z.choices), len(z.row), *z.row)]
    return [b.version, saving.size(b.request.plan), *saving.plan_numbers(b.request.plan), b.request.fuel, *saving.decided(b.request.given), len(b.spots) if amount is None else amount, *spots]


def text(b: Bundle, amount: int | None = None) -> str:
    return "".join(f"{n}." for n in numbers_of(b, amount))


def read(source: str) -> Bundle | None:
    try:
        s = saving.Strict(source)
        version, nodes, plan, fuel = s.one(), s.one(), s.plan(), s.one()
        given = s.many(s.pair)
        spots = s.many(lambda: Spot(s.many(s.pair), s.many(s.bit)))
    except saving.Malformed:
        return None
    return Bundle(version, requested(fuel, given, plan), spots) if nodes == saving.size(plan) and s.at == len(s.numbers) else None


@dataclass(frozen=True)
class Caller:
    """A request, and its places in the order of the search"""
    request: Request
    places: list[Place]
    number: dict[Spot, int]

    @staticmethod
    def of(r: Request) -> "Caller":
        places = every_place(r)
        return Caller(r, places, {Spot(p.choices, p.row): q for q, p in enumerate(places)})

    def on_from(self, z: Spot, k: int) -> str:
        return f"{printed(self.places, self.number[z], k)};" if z in self.number else "-;"

    def all_from(self, spots: Iterable[Spot], k: int) -> str:
        return "".join(self.on_from(z, k) for z in spots)

    def opened(self, source: str, k: int) -> str:
        """What `m` prints"""
        b = read(source)
        if b is None:
            return "malformed"
        if b.version != VERSION:
            return "other version"
        if b.request.plan != self.request.plan:
            return "other plan"
        return self.all_from(b.spots, k) if (b.request.fuel, b.request.given) == (self.request.fuel, self.request.given) else "other run"


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca33i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca33i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = saving.plans.earlier.Program(root / "out" / "Main", root / "ca33i" / ".hpc")
    return made


def asked(keys: Keys, numbers: Sequence[int], less: int, levels: int) -> Asked:
    made: Asked = telling.Asked(keys, tuple(numbers), less, levels)
    return made


def again(keys: Keys, numbers: Sequence[int], less: int, levels: int, k: int, r: Request) -> str:
    return " ".join(["p", f"{less}.", f"{levels}.", f"{k}.", telling.keys_text(keys), telling.numbers_text(numbers), asking(r)])


@dataclass(frozen=True)
class Case:
    caller: Caller
    numbers: tuple[int, ...]                         # of rows, some of them behind the last one
    picked: tuple[Row, ...]
    ask: Asked
    by_number: str                                   # `p`
    k: int

    @property
    def spots(self) -> tuple[Spot, ...]:
        return tuple(spot_of(row.text) for row in self.picked)

    @property
    def bundle(self) -> Bundle:
        return Bundle(VERSION, self.caller.request, self.spots)


def cases_of(rng: random.Random) -> Iterator[Case]:
    for r in small():
        caller = Caller.of(r)
        for _, keys in some_keys(rng, r):
            found = rows(r, keys)
            numbers = tuple(rng.randrange(len(found) + 2) for _ in range(rng.randrange(6)))
            less, levels, k = rng.choice((0, 1, 3)), rng.randrange(3), rng.choice((1, 2, 1000))
            yield Case(caller, numbers, tuple(found[n] for n in numbers if n < len(found)), asked(keys, numbers, less, levels), again(keys, numbers, less, levels, k, r), k)


def changes(rng: random.Random, c: Case, t: str) -> Iterator[tuple[str, Caller, str]]:
    """A caller, and a text that was changed or that is another caller's"""
    b, caller, r = c.bundle, c.caller, c.caller.request
    at, digit = rng.randrange(len(t)), rng.choice("0123456789.")
    yield "cut off", caller, t[:at]
    yield "one symbol changed", caller, t[:at] + digit + t[at + 1:]
    yield "one symbol more", caller, t[:at] + digit + t[at:]
    yield "something behind", caller, t + digit
    yield "the number of places one larger", caller, text(b, len(b.spots) + 1)
    if b.spots:
        x = rng.randrange(len(b.spots))
        z = b.spots[x]
        flipped = replace(z, row=(1 - z.row[0], *z.row[1:])) if z.row else z
        other = rng.choice(caller.places)
        yield "the number of places one smaller", caller, text(b, len(b.spots) - 1)
        yield "a place left out, and the number kept", caller, text(replace(b, spots=b.spots[:x] + b.spots[x + 1:]), len(b.spots))
        yield "a place left out, and the number too", caller, text(replace(b, spots=b.spots[:x] + b.spots[x + 1:]))
        yield "the last bit of one row changed", caller, text(replace(b, spots=(*b.spots[:x], flipped, *b.spots[x + 1:])))
        yield "the place of another answer", caller, text(replace(b, spots=(*b.spots[:x], Spot(other.choices, other.row), *b.spots[x + 1:])))
    yield "another version", caller, text(replace(b, version=3))
    yield "another fuel", caller, text(replace(b, request=requested(r.fuel + 1, r.given, r.plan)))
    yield "another first decision", caller, text(replace(b, request=requested(r.fuel, (("11111", 1), *r.given), r.plan)))
    yield "another plan", Caller.of(requested(r.fuel, r.given, altered(rng, r.plan))), t
    yield "a single text", caller, text_of(r, (), ())


def compared(program: Program) -> list[str]:
    rng = random.Random(3330)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()

    def same(requests: list[str], want: list[str]) -> list[str]:
        """Each call is one new process."""
        got = [line.strip() for line in program.ask(requests, every)]
        for request, w, g in zip(requests, want, got, strict=True):
            if g != w.strip():
                fail(f"{request}: the program prints {g!r}; expected {w!r}")
        return got

    cases = list(cases_of(rng))
    texts = same([c.ask.line("b", asking(c.caller.request)) for c in cases], [text(c.bundle) for c in cases])
    singles = same([c.ask.line("a", asking(c.caller.request)) for c in cases], ["".join(f"{row.text};" for row in c.picked) for c in cases])
    # Every text goes to another process.
    want = [c.caller.all_from(c.spots, c.k) for c in cases]
    same([f"m {c.k}. {asking(c.caller.request)} {t}" for c, t in zip(cases, texts, strict=True)], want)
    same([" ".join(["i", f"{c.k}.", asking(c.caller.request), *t.split(";")[:-1]]) for c, t in zip(cases, singles, strict=True)], want)
    same([f"f {c.k}. {asking(c.caller.request)} {t}" for c, t in zip(cases, texts, strict=True)], [c.caller.all_from(c.spots[:1], c.k) for c in cases])
    # By number a row that isn't there has a dash.
    dashes = []
    for c in cases:
        left = iter(want_one := [c.caller.on_from(z, c.k) for z in c.spots])
        whole = len(rows(c.caller.request, c.ask.keys))
        dashes.append("".join(next(left) if n < whole else "-;" for n in c.numbers))
        seen["rows"] += len(want_one)
        seen["numbers without a row, which leave no place"] += len(c.numbers) - len(want_one)
        seen["texts without a place"] += not c.spots
        seen["texts with one place twice"] += len(set(c.spots)) < len(c.spots)
        seen["places behind a split"] += sum(bool(z.choices) for z in c.spots)
        seen["texts with a first decision"] += bool(c.caller.request.given)
    same([c.by_number for c in cases], dashes)

    changed = [(what, caller, c.k, new) for c, t in zip(cases, texts, strict=True) for what, caller, new in changes(rng, c, t) if new != t or caller is not c.caller]
    judged = [caller.opened(new, k) for _, caller, k, new in changed]
    same([f"m {k}. {asking(caller.request)} {new}" for _, caller, k, new in changed], judged)
    ends: dict[str, Counter[str]] = {}
    for (what, *_), end in zip(changed, judged, strict=True):
        kind = end if end in ("malformed", "other version", "other plan", "other run") else "accepted, a place is missing" if "-;" in end else "accepted"
        ends.setdefault(what, Counter())[kind] += 1
    always = {"cut off": "malformed", "something behind": "malformed", "the number of places one larger": "malformed", "the number of places one smaller": "malformed", "a place left out, and the number kept": "malformed",
              "a place left out, and the number too": "accepted", "the place of another answer": "accepted", "another version": "other version", "another fuel": "other run", "another first decision": "other run", "another plan": "other plan"}
    if any(set(ends[what]) != {end} for what, end in always.items()) or "accepted, a place is missing" not in ends["the last bit of one row changed"] or not set(ends["a single text"]) <= {"malformed", "other version"}:
        fail(f"a change isn't judged as it should be: {ends}")
    # CA32I's reader never takes the new text.
    theirs = Counter(line.strip() for line in program.ask([f"i 1. {asking(c.caller.request)} {t}" for c, t in zip(cases, texts, strict=True)], every))
    if not set(theirs) <= {"malformed;", "other version;"}:
        fail(f"CA32I's reader takes a text of this step: {theirs}")
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    empty = asking(cases[0].caller.request)
    malformed = [" ", "b", f"b 0. 0. 0. 0. {empty} 1.", f"b 0. 0. 1. 0. {empty}", f"m {empty} {empty}", "m 1. 1. 1.", f"m 1. {empty}", f"i {empty}", f"p 0. 0. 0. 0. {empty}", f"q 0. {empty}"]
    if refused := [line for line in program.ask(malformed, every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(cases)} requests with keys and row numbers. One process writes one text for the rows, equal to the account's text, and their single texts; a new process goes on from each place,",
            "with the account's answers and status, from the one text, from the single texts, and by the numbers again", *(f"  {what}: {n}" for what, n in seen.items()),
            f"changed texts: {len(changed)}, each judged by the account's own strict reader and list of places", *(f"  {what}: " + ", ".join(f"{end} {n}" for end, n in sorted(c.items())) for what, c in ends.items()),
            "the new texts with CA32I's reader of single texts: " + ", ".join(f"{end.strip(';')} {n}" for end, n in sorted(theirs.items())), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger plans, with 64 equal bits in front of each name

FUEL: Final = 1000
ANSWERS: Final = 4
AMOUNTS: Final = (1, 16, 64)


@dataclass(frozen=True)
class Large:
    what: str
    caller: Caller
    keys: Keys
    numbers: tuple[int, ...]
    texts: tuple[str, ...]                           # the rows' single texts

    @property
    def bundle(self) -> str:
        return text(Bundle(VERSION, self.caller.request, tuple(map(spot_of, self.texts))))


def larger() -> Iterator[Large]:
    rng = random.Random(3331)
    for what, plan in {"one block of 4 names": saving.free(101, 4), "one block of 14 names": saving.free(101, 14), "33 blocks of 2 names in a chain": saving.chain(32, saving.free(101, 2)), "32 blocks of 4 names in a tree": telling.tree(1, 5)}.items():
        caller = Caller.of(requested(FUEL, (), plan))
        keys = tuple(names_of(plan)[::-1])
        for amount in AMOUNTS:
            numbers = tuple(sorted(rng.choices(range(2 ** len(keys)), k=amount)))
            texts = []
            for n in numbers:                        # no plan here has a guard, so row number n has the bits of n
                row = follow(caller.request, dict(zip(keys, map(int, f"{n:0{len(keys)}b}"), strict=True)))
                assert row
                texts.append(row.text)
            yield Large(f"{what}, {amount} rows", caller, keys, numbers, tuple(texts))


def engines(x: Large) -> Iterator[tuple[str, str, str]]:
    """The name, the line, and what it should print"""
    plan, ask, spots = asking(x.caller.request), asked(x.keys, x.numbers, 15, 2), [spot_of(t) for t in x.texts]
    every, first = x.caller.all_from(spots, ANSWERS), x.caller.all_from(spots[:1], 1)
    yield "b", ask.line("b", plan), x.bundle
    yield "a", ask.line("a", plan), "".join(f"{t};" for t in x.texts)
    yield "m", f"m {ANSWERS}. {plan} {x.bundle}", every
    yield "i", " ".join(["i", f"{ANSWERS}.", plan, *x.texts]), every
    yield "p", again(x.keys, x.numbers, 15, 2, ANSWERS, x.caller.request), every
    yield "m first", f"f 1. {plan} {x.bundle}", first
    yield "i first", f"i 1. {plan} {x.texts[0]}", first
    yield "p first", again(x.keys, x.numbers[:1], 15, 2, 1, x.caller.request), first


EXPLAINED: Final = (f"Engines: b one text for the rows by number, a their single texts; and in another process, for {ANSWERS} answers from each of these rows: m with the one text, i with the single texts, p by their numbers again.",
                    "`first`: the first of the rows alone, one answer. The one text still holds all places then; of the others only what belongs to this row is sent")
COUNTED: Final = (("CA15A.Solve", "store"), ("CA23G.Cursor", "next'45'in"), ("CA22B.Text", "read'45'digit"), ("CA22B.Text", "digits'45'by"), ("CA22B.Text", "same"), ("CA32I.Saved", "same'45'plan"))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: solver starts (CA15A.Solve.store), steps to a next row (CA23G.Cursor.next-in), digits read, digits written, symbols compared (CA22B.Text), comparisons of plans (CA32I.Saved.same-plan)",
             *EXPLAINED, "the symbols are of the texts that are written or sent, without the request", "case, engine | symbols | solver | rows | read | written | compared | plans"]
    for x in larger():
        for engine, line, want in engines(x):
            answer, counts = program.work(line)
            if answer.strip() != want:
                fail(f"{x.what}, {engine}: {answer[:2000]}; expected {want[:2000]}")
            symbols = {"b": len(x.bundle), "m": len(x.bundle), "a": sum(map(len, x.texts)), "i": sum(map(len, x.texts)), "p": 0, "m first": len(x.bundle), "i first": len(x.texts[0]), "p first": 0}[engine]
            lines.append(f"{x.what}, {engine} | {symbols} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
    return lines


def timed(program: Program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*((x.what, *e) for x in larger() for e in engines(x)), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(line: str, want: str) -> float:
        requests = "\n".join([line] * REPEATED) if line else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if [got.strip() for got in done.stdout.split("\n")[:-1]] != ([want] * REPEATED if line else []):
            fail(f"{line[:2000]}: {done.stdout[:2000]}")
        return 1000 * taken

    for n in range(-1, ROUNDS):
        for what, engine, line, want in random.Random(n).sample(every, len(every)):
            taken = once(line, want)
            if n >= 0:
                raw.append((what, engine, n, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw. No run took longer than 600 s.", *EXPLAINED, "case, engine | time | allocated | live"]
    for what, engine, line, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (what, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([line] * REPEATED), capture_output=True, text=True, check=True)
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{what}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        if command == "time":
            load = os.getloadavg()[0]
            shown, raw = timed(program)
            shown = f"processors {os.cpu_count()}, load before {load:.2f}\n{shown}"
            (STUDY / "times.txt").write_text(shown)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("case", "engine", "round", "milliseconds"), *raw])
            print(shown, end="")
            return
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
