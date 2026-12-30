#!/usr/bin/env python3
"""Step CA36N: one pass over the references of a shared text says what CA35T's strict reader says, compiled. Its answers, by an index of the
places that were met and by a list of them, are compared with an account in Python that makes the one form and compares, for all small texts, for texts of
the writer, for others that say the same, and for changed ones. The work of the pass is counted, and it is timed beside CA35T's strict reader
(doc/reports/REPORT-CA36N.md). Run by hand; the study's check covers agda/clients/CA36N and agda/test/refused/CA36N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36n/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36n/run.py record'         the same, but write agda/ca36n/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36n/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca36n" / "recorded.txt"

type Keys = tuple[str, ...]


# What this account uses of CA35T's, and its types. It is loaded by its path, so mypy can't see it there.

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


_spec = importlib.util.spec_from_file_location("ca35t_run", HERE / "ca35t" / "run.py")
assert _spec and _spec.loader
before = importlib.util.module_from_spec(_spec)
sys.modules["ca35t_run"] = before
_spec.loader.exec_module(before)

VERSION: Final[int] = before.before.VERSION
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
a_shared: Callable[[int, Request, tuple[Spot, ...], tuple[int | None, ...]], Shared] = before.a_shared
read: Callable[[str], Shared | None] = before.read
told: Callable[[Caller, Shared | None, int], str] = before.told
changes: Callable[[random.Random, Caller, Shared], Iterator[tuple[str, Caller, str]]] = before.changes
others: Callable[[random.Random, Shared], Iterator[tuple[str, Shared]]] = before.others
one_form: Callable[[Shared], Shared] = before.one_form
in_form: Callable[[Shared], bool] = before.in_form
refused: Callable[[str], bool] = before.refused
asking: Callable[[Request], str] = before.asking
once: Callable[..., tuple[float, dict[str, str]]] = before.once
program_at: Callable[[Path, Path], Program] = before.program_at


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36n: {message}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca36n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca36n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return program_at(root / "out" / "Main", root / "ca36n" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------
# What the pass must say, by writing the one form and comparing, and never by a pass over the references

def form(t: str) -> str:
    s = read(t)
    if s is None:
        return "malformed"
    if nowhere := [i for i in s.references if i is not None and i >= len(s.spots)]:
        return f"nowhere {nowhere[0]}"
    return "in form" if text(one_form(s)) == t else "another"


def strictly(caller: Caller, t: str, k: int) -> str:
    reply = told(caller, read(t), k)
    return reply if refused(reply) or form(t) == "in form" else "other form"


def small(r: Request, spots: Sequence[Spot]) -> Iterator[str]:
    """All texts with at most three places, of two, and at most four references: misses, those places, and one behind them"""
    for many in range(4):
        for places in itertools.product(spots, repeat=many):
            for amount in range(5):
                for references in itertools.product((None, *range(many + 1)), repeat=amount):
                    yield text(a_shared(VERSION, r, places, references))


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    rng = random.Random(3650)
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
    plan = tree(1, 2)
    r = requested(9, (), plan)
    # Two places of this request, and one text more for each: what a small text says doesn't depend on which places they are.
    two = [spot_of(row.text) for row in rows(r, tuple(names_of(plan)))[:2]]
    cases += [("all small texts", caller_of(r), t) for t in small(r, two)]
    forms = [form(t) for _, _, t in cases]
    for (what, _, t), f in zip(cases, forms, strict=True):
        s_ = read(t)
        if (f == "in form") != (s_ is not None and not f.startswith("nowhere") and in_form(s_)):
            fail(f"the account doesn't agree with itself: {what}, {t}")
    for letter in "IS":
        same([f"{letter} {t}" for _, _, t in cases], forms)
    # Three answers from each place, by CA35T's reader and by both of this step
    replies = [strictly(caller, t, 3) for _, caller, t in cases]
    for letter in "hHL":
        same([f"{letter} 3. {asking(caller.request)} {t}" for _, caller, t in cases], replies)
    columns = ("texts", "taken", "other form", "no place", "other header or malformed", "unchanged by the normaliser and refused", "no place behind another fault")
    ends: dict[str, Counter[str]] = {}
    for (what, _, t), f, reply in zip(cases, forms, replies, strict=True):
        count, m = ends.setdefault(what, Counter()), read(t)
        count["texts"] += 1
        count["taken"] += not refused(reply) and reply != "other form"
        count["other form"] += reply == "other form"
        count["no place"] += reply.startswith("no place")
        count["other header or malformed"] += refused(reply) and reply != "other form" and not reply.startswith("no place")
        count["unchanged by the normaliser and refused"] += refused(reply) and (m is None or text(one_form(m)) == t)
        if m is not None and f.startswith("nowhere"):
            front = m.references[:m.references.index(int(f.split()[1]))]
            count["no place behind another fault"] += len(set(m.spots)) < len(m.spots) or not in_form(a_shared(m.version, m.request, m.spots[:len({*front} - {None})], front))
    total: Counter[str] = Counter()
    for count in ends.values():
        total += count
    malformed = ["I", "H", "S 1. 2.x", "I 1. 1.", f"H 1. {asking(cases[0][1].request)}", "L 1. 1. 1."]
    if answered := [got for got in said(malformed) if got not in ("not a request", "malformed")]:
        fail(f"a malformed request is answered: {answered}")
    if not all(total[c] for c in columns):
        fail(f"the cases are too weak: {ends}")
    return [f"compared: {len(cases)} texts. What the pass says by the index and by the list, and the reply of CA35T's strict reader and of both ways here",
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
    rng = random.Random(3651)
    plan = tree(1, 7)
    r = requested(1000, (), plan)
    caller = caller_of(r)
    keys = names_of(plan)[::-1]
    found: list[Spot] = []
    # No plan here has a guard, so row number n has the bits of n.
    for n in rng.sample(range(2 ** len(keys)), 2048):
        row = follow(r, dict(zip(keys, map(int, f"{n:0{len(keys)}b}"), strict=True)))
        assert row is not None
        found.append(spot_of(row.text))

    def load(name: str, spots: Sequence[Spot], references: Iterable[int], asked: Caller = caller) -> Load:
        return Load(name, asked, a_shared(VERSION, r, tuple(spots), tuple(references)))

    for amount in (16, 256, 1024, 2048):
        yield load(f"{amount} different places, each once", found[:amount], range(amount))
    yield load("64 different places, each 16 times", found[:64], [*range(64)] * 16)
    yield load("16 different places, each 64 times", found[:16], [*range(16)] * 64)
    many = found[:1024]
    yield load("1024 places, the last reference to no place", many, [*range(1024), 1024])
    yield load("1024 places, the last one stands twice", [*many[:1023], many[0]], range(1024))
    yield load("1024 places, the second one stands twice", [many[0], many[0], *many[2:]], range(1024))
    yield load("1024 places, the first reference to the last", many, [1023, *range(1023)])
    yield load("1024 places, the first reference to no place", many, [5000, *range(1024)])
    yield load("1024 places, of another run", many, range(1024), caller_of(requested(999, (), plan)))


@dataclass(frozen=True)
class Run:
    load: Load
    way: str
    line: str
    want: str


def runs() -> Iterator[Run]:
    for x in loads():
        t = text(x.shared)
        reply = strictly(x.caller, t, 1)
        for way, letter in (("CA35T: write again", "h"), ("one pass, index", "H"), ("one pass, list", "L")):
            yield Run(x, way, f"{letter} 1. {asking(x.caller.request)} {t}", reply)


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: references walked (walk) and only bounded (bounds), comparisons of two places (same-spot), steps of an index along keys (meet), places put in (put), "
             "steps that make keys (spell), steps to a place for a reply or for writing (at), numbers written, the check of the spelling by the decoder included",
             "request | places | references | symbols | reply | way | walk | bounds | same-spot | meet | put | spell | at | numbers written"]
    for run in runs():
        answer, ticks = program.work(run.line)
        if answer.strip() != run.want:
            fail(f"{run.load.name}, {run.way}: {answer[:2000]}; expected {run.want[:2000]}")
        trie, here, s = program.functions(ticks, "CA11C.Compressed"), program.functions(ticks, "CA36N.OnePass"), run.load.shared
        short = run.want if refused(run.want) or run.want == "other form" else "taken"
        lines.append(f"{run.load.name} | {len(s.spots)} | {len(s.references)} | {len(text(s))} | {short} | {run.way} | {here.get('walk', 0)} | {here.get('bounds', 0)} | "
                     f"{program.functions(ticks, 'CA35T.Canonical').get(chr(39).join(('same', '45', 'spot')), 0)} | {trie.get('meet', 0)} | {trie.get('put', 0)} | "
                     f"{program.functions(ticks, 'CA35N.Indexed').get('spell', 0)} | {program.functions(ticks, 'CA34T.Once').get('at', 0)} | {program.functions(ticks, 'CA22B.Text').get('write', 0)}")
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
