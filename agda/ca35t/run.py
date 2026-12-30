#!/usr/bin/env python3
"""Step CA35T: texts of CA34T's version 3 are put in one form, and what CA34T's reader says of them stays the same, compiled. The one form,
the strict reader and all replies are compared with an account in Python that has its own reader and writer: texts of the writer, others that say the same
in another way, and changed ones. What the normaliser does is counted, and it is timed beside reading (doc/reports/REPORT-CA35T.md). Run by
hand; the study's check covers agda/clients/CA35T and agda/test/refused/CA35T only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35t/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35t/run.py record'         the same, but write agda/ca35t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35t/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import itertools
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35t" / "recorded.txt"

type Keys = tuple[str, ...]


# What this account uses of CA34T's, and its types. It is loaded by its path, so mypy can't see it there.

class Plan(Protocol):
    pass


class Request(Protocol):
    pass


class Spot(Protocol):
    @property
    def choices(self) -> tuple[tuple[str, int], ...]: ...
    @property
    def row(self) -> tuple[int, ...]: ...


class Row(Protocol):
    text: str


class Caller(Protocol):
    @property
    def request(self) -> Request: ...


class Asked(Protocol):
    @property
    def keys(self) -> Keys: ...


class Case(Protocol):
    @property
    def caller(self) -> Caller: ...
    @property
    def ask(self) -> Asked: ...


class Shared(Protocol):
    @property
    def version(self) -> int: ...
    @property
    def spots(self) -> tuple[Spot, ...]: ...
    @property
    def references(self) -> tuple[int | None, ...]: ...
    @property
    def request(self) -> Request: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca34t_run", HERE / "ca34t" / "run.py")
assert _spec and _spec.loader
before = importlib.util.module_from_spec(_spec)
sys.modules["ca34t_run"] = before
_spec.loader.exec_module(before)

rows: Callable[[Request, Keys], list[Row]] = before.rows
follow: Callable[[Request, dict[str, int]], Row | None] = before.follow
names_of: Callable[[Plan], list[str]] = before.names_of
requested: Callable[[int, tuple[tuple[str, int], ...], Plan], Request] = before.requested
spot_of: Callable[[str], Spot] = before.spot_of
caller_of: Callable[[Request], Caller] = before.caller_of
cases_of: Callable[[random.Random], Iterator[Case]] = before.cases_of
tree: Callable[[int, int], Plan] = before.tree
shared: Callable[[Request, Iterable[Spot | None]], Shared] = before.shared
text: Callable[[Shared], str] = before.text
a_shared: Callable[[int, Request, tuple[Spot, ...], tuple[int | None, ...]], Shared] = before.Shared
a_spot: Callable[[tuple[tuple[str, int], ...], tuple[int, ...]], Spot] = before.a_spot
read: Callable[[str], Shared | None] = before.read
told: Callable[[Caller, Shared | None, int], str] = before.told
changes: Callable[[random.Random, Caller, Shared], Iterator[tuple[str, Caller, str]]] = before.changes
asking: Callable[[Request], str] = before.asking
once: Callable[..., tuple[float, dict[str, str]]] = before.once
program_at: Callable[[Path, Path], Program] = before.saving.plans.earlier.Program


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35t: {message}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca35t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca35t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return program_at(root / "out" / "Main", root / "ca35t" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------
# The one form, apart from the Agda sources

def spots_named(s: Shared) -> list[Spot | None] | None:
    """What each reference leads to, or nothing if one leads nowhere"""
    if any(i is not None and i >= len(s.spots) for i in s.references):
        return None
    return [None if i is None else s.spots[i] for i in s.references]


def one_form(s: Shared) -> Shared:
    named = spots_named(s)
    if named is None:
        return s
    places = tuple(dict.fromkeys(z for z in named if z is not None))
    number = {z: i for i, z in enumerate(places)}
    return a_shared(s.version, s.request, places, tuple(None if z is None else number[z] for z in named))


def in_form(s: Shared) -> bool:
    """By the places and references alone, and not by making the form"""
    needed = 0
    for i in s.references:
        if i is not None:
            if i > needed:
                return False
            needed += i == needed
    return needed == len(s.spots) == len(set(s.spots))


def refused(reply: str) -> bool:
    return reply.startswith(("malformed", "other ", "no place"))


def strictly(caller: Caller, s: Shared | None, k: int) -> str:
    reply = told(caller, s, k)
    return reply if s is None or refused(reply) or in_form(s) else "other form"


FOREIGN: Final = a_spot((("0000000000", 1),), (0,))


def others(rng: random.Random, s: Shared) -> Iterator[tuple[str, Shared]]:
    """The same said in another way, and texts with a fault besides"""
    def made(spots: Sequence[Spot], references: Iterable[int | None]) -> Shared:
        return a_shared(s.version, s.request, tuple(spots), tuple(references))

    def mixed(pool: list[Spot]) -> Shared:
        """The places in any order. A reference takes any of the equal ones."""
        rng.shuffle(pool)
        where: dict[Spot, list[int]] = {}
        for at, z in enumerate(pool):
            where.setdefault(z, []).append(at)
        return made(pool, (None if i is None else rng.choice(where[s.spots[i]]) for i in s.references))

    if len(s.spots) > 1:
        yield "places in any order", mixed([*s.spots])
        at = rng.randrange(1, len(s.spots))
        gone = made(s.spots, (0 if i == at else i for i in s.references))
        yield "a place that lost its references", gone
    if s.spots:
        yield "places that stand twice", mixed([*s.spots, *rng.choices(s.spots, k=rng.randrange(1, 4))])
        yield "a place for each number", made([s.spots[i] for i in s.references if i is not None],
                                              (None if i is None else sum(j is not None for j in s.references[:at]) for at, i in enumerate(s.references)))
        yield "twice, unused, of no request, and in any order", mixed([*s.spots, *rng.choices(s.spots, k=2), FOREIGN, FOREIGN])
        yield "a place twice, and a reference to no place", made([*s.spots, s.spots[0]], [*s.references, len(s.spots) + 1 + rng.randrange(20)])
    yield "a place that no request has, asked for twice", made([FOREIGN, *s.spots, FOREIGN], [0, *(None if i is None else i + 1 for i in s.references), len(s.spots) + 1])


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    rng = random.Random(3550)
    every = program.path.parent / "all.tix"

    def said(requests: list[str]) -> list[str]:
        """Each call is one new process."""
        return [got.strip() for got in program.ask(requests, every)]

    def same(requests: list[str], want: Sequence[str]) -> None:
        for request, w, got in zip(requests, want, said(requests), strict=True):
            if got != w:
                fail(f"{request}: the program prints {got!r}; expected {w!r}")

    cases: list[tuple[str, Caller, str]] = []
    # Every eighth of CA34T's requests, since each gives about 20 texts
    for c in itertools.islice(cases_of(rng), 0, None, 8):
        r = c.caller.request
        found = rows(r, c.ask.keys)
        pool = [rng.randrange(len(found) + 2) for _ in range(rng.randrange(1, 9))]
        s = shared(r, (spot_of(found[n].text) if n < len(found) else None for n in (rng.choice(pool) for _ in range(rng.randrange(14)))))
        cases.append(("as CA34T writes it", c.caller, text(s)))
        cases += [(what, c.caller, text(o)) for what, o in others(rng, s)]
        cases += [(f"changed: {what}", caller, t) for what, caller, t in changes(rng, c.caller, s)]
    # The form can be longer: a place that is needed late and often gets a number with one digit more.
    r = cases[0][1].request
    late = a_shared(before.VERSION, r, tuple(a_spot((), (i & 1, i >> 1 & 1, i >> 2 & 1, i >> 3)) for i in range(11)), (*range(1, 11), 0, 0, 0, 0))
    cases.append(("eleven places, the first one needed last and often", cases[0][1], text(late)))
    meant = [read(t) for _, _, t in cases]
    forms = [t if s is None else text(one_form(s)) for (_, _, t), s in zip(cases, meant, strict=True)]
    for (what, _, t), m, form in zip(cases, meant, forms, strict=True):
        stays = m is None or spots_named(m) is None or in_form(m)
        if stays != (form == t) or what == "as CA34T writes it" and not (m is not None and in_form(m)):
            fail(f"the account doesn't agree with itself: {what}, {t}")
    same([f"c {t}" for _, _, t in cases], forms)
    same([f"c {t}" for t in forms], forms)
    # CA34T's reader, another process, says the same to both. Three answers from each place
    before_, after = ([f"v 3. {asking(caller.request)} {t}" for (_, caller, _), t in zip(cases, ts, strict=True)] for ts in ([t for _, _, t in cases], forms))
    replies = [told(caller, s, 3) for (_, caller, _), s in zip(cases, meant, strict=True)]
    same(before_, replies)
    same(after, replies)
    same(["h" + q[1:] for q in before_], [strictly(caller, s, 3) for (_, caller, _), s in zip(cases, meant, strict=True)])
    same(["h" + q[1:] for q in after], replies)
    ends: dict[str, Counter[str]] = {}
    for (what, _, t), m, form, reply in zip(cases, meant, forms, replies, strict=True):
        count = ends.setdefault(what, Counter())
        accepted = not refused(reply)
        count["texts"] += 1
        count["can't be decoded"] += m is None
        count["accepted"] += accepted
        count["accepted, other form"] += accepted and form != t
        count["shorter after"] += len(form) < len(t)
        count["longer after"] += len(form) > len(t)
    total: Counter[str] = Counter()
    for count in ends.values():
        total += count
    columns = ("texts", "can't be decoded", "accepted", "accepted, other form", "shorter after", "longer after")
    malformed = ["c", "h", "c 1. 2.x", "c 1. 1.", f"h 1. {asking(cases[0][1].request)}", "h 1. 1. 1."]
    if answered := [got for got in said(malformed) if got != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    if not all(total[c] for c in columns) or ends["as CA34T writes it"]["accepted, other form"]:
        fail(f"the cases are too weak: {ends}")
    return [f"compared: {len(cases)} texts. The one form, the form of the form, three answers for each number by CA34T's reader from both, and what the strict reader says to both",
            "text | " + " | ".join(columns), *(f"{what} | " + " | ".join(str(count[c]) for c in columns) for what, count in [*ends.items(), ("all", total)]),
            f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Texts for a plan with 128 blocks and 64 equal bits in front of each name

@dataclass(frozen=True)
class Load:
    name: str
    caller: Caller
    shared: Shared


def loads() -> Iterator[Load]:
    rng = random.Random(3551)
    plan = tree(1, 7)
    r = requested(1000, (), plan)
    caller = caller_of(r)
    keys = names_of(plan)[::-1]

    def places(amount: int) -> list[Spot]:
        """No plan here has a guard, so row number n has the bits of n."""
        found: list[Spot] = []
        for n in rng.sample(range(2 ** len(keys)), amount):
            row = follow(r, dict(zip(keys, map(int, f"{n:0{len(keys)}b}"), strict=True)))
            assert row is not None
            found.append(spot_of(row.text))
        return found

    def load(name: str, spots: Sequence[Spot], references: Iterable[int]) -> Load:
        return Load(name, caller, a_shared(before.VERSION, r, tuple(spots), tuple(references)))

    for amount in (16, 256, 1024):
        yield load(f"{amount} places, in the form", places(amount), range(amount))
    many = places(1024)
    yield load("1024 places, needed from the last on", many, reversed(range(1024)))
    few = places(64)
    yield load("1024 places, 64 different ones", [few[i % 64] for i in range(1024)], range(1024))
    yield load("1024 places, 64 of them needed 16 times", many, (rng.sample(range(1024), 64) * 16))
    yield load("64 places, needed 16 times, in the form", few, [*range(64)] * 16)


@dataclass(frozen=True)
class Run:
    load: Load
    way: str
    line: str
    want: str


def runs() -> Iterator[Run]:
    for x in loads():
        t, r = text(x.shared), asking(x.caller.request)
        form = text(one_form(x.shared))
        yield Run(x, "normalise", f"c {t}", form)
        yield Run(x, "CA34T's reader", f"v 1. {r} {t}", told(x.caller, x.shared, 1))
        if form == t:
            yield Run(x, "strict reader", f"h 1. {r} {t}", told(x.caller, x.shared, 1))
        else:
            yield Run(x, "strict reader", f"h 1. {r} {t}", "other form")
            yield Run(x, "CA34T's reader, after", f"v 1. {r} {form}", told(x.caller, x.shared, 1))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps to a place (at), steps of the index along keys (meet), places put in (put), steps that make keys (spell), numbers of the text read, by their digits",
             "request | places | references | symbols | places after | symbols after | way | at | meet | put | spell | digits read"]
    for run in runs():
        answer, ticks = program.work(run.line)
        if answer.strip() != run.want:
            fail(f"{run.load.name}, {run.way}: {answer[:2000]}; expected {run.want[:2000]}")
        trie, s, form = program.functions(ticks, "CA11C.Compressed"), run.load.shared, one_form(run.load.shared)
        lines.append(f"{run.load.name} | {len(s.spots)} | {len(s.references)} | {len(text(s))} | {len(form.spots)} | {len(text(form))} | {run.way} | {program.functions(ticks, 'CA34T.Once').get('at', 0)} | "
                     f"{trie.get('meet', 0)} | {trie.get('put', 0)} | {program.functions(ticks, 'CA35N.Indexed').get('spell', 0)} | {program.functions(ticks, 'CA22B.Text').get(chr(39).join(('read', '45', 'digit')), 0)}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------

LIMIT: Final = 120.0


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan = [("start and stop", "-", "", ""), *((run.load.name, run.way, run.line, run.want) for run in runs())]
    taken: list[list[float]] = [[] for _ in plan]
    allocated: list[int] = [0 for _ in plan]
    print(f"processors {os.cpu_count()}, load before {os.getloadavg()[0]:.2f}")
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated bytes"])
        for turn in range(rounds + 1):
            for at in random.Random(turn).sample(range(len(plan)), len(plan)):
                name, way, request, want = plan[at]
                elapsed, seen = once(program, request, want)
                if turn:
                    taken[at].append(elapsed)
                    allocated[at] = int(seen["bytes allocated"])
                    table.writerow([turn, name, way, f"{elapsed:.3f}", seen["bytes allocated"]])
    print(f"limits: {LIMIT:.0f} s, heap 3 GB; -rtsopts; one warm-up, then {rounds} rounds, the order mixed; none stopped or skipped")
    print("elapsed: the whole process, with reading the request; live: the largest in one more run with -G1 -A64k -F0.1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for (name, way, request, want), times, bytes_ in zip(plan, taken, allocated, strict=True):
        _, seen = once(program, request, want, "-G1", "-A64k", "-F0.1")
        print(f"{name} | {way} | {statistics.median(times):.1f} ({min(times):.1f}-{max(times):.1f}) | {bytes_ / 1e6:.1f} | {int(seen['max_bytes_used']) / 1e6:.2f}")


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
