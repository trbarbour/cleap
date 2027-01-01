#!/usr/bin/env python3
"""Step CA37N: the references of a shared text are followed in a tree of its places. The replies, and what is refused, are compared with CA34T's reader, CA36N's strict one
and an account in Python, for all small texts, for texts of the writer, for others that say the same, and for changed ones. Following references alone is compared with
Python's lists. What the readers do is counted and timed, and so is following references alone, to see from how many places on the tree is worth it
(doc/reports/REPORT-CA37N.md). Run by hand; the study's check covers agda/clients/CA37N and agda/test/refused/CA37N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37n/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37n/run.py record'         the same, but write agda/ca37n/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37n/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca37n" / "recorded.txt"

type Keys = tuple[str, ...]


# What this account uses of CA36N's, and its types. It is loaded by its path, so mypy can't see it there.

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


_spec = importlib.util.spec_from_file_location("ca36n_run", HERE / "ca36n" / "run.py")
assert _spec and _spec.loader
before = importlib.util.module_from_spec(_spec)
sys.modules["ca36n_run"] = before
_spec.loader.exec_module(before)

VERSION: Final[int] = before.VERSION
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
    sys.exit(f"ca37n: {message}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca37n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca37n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return program_at(root / "out" / "Main", root / "ca37n" / ".hpc")


strictly: Callable[[Caller, str, int], str] = before.strictly       # by writing the one form and comparing
small: Callable[[Request, Sequence[Spot]], Iterator[str]] = before.small


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Alone:
    """Following references alone: `again` times, each time with `many` other places. Place i holds a number: how many rounds are left, and i"""
    many: int
    again: int
    references: tuple[int | None, ...]

    def line(self, way: str) -> str:
        return f"{way} {self.many}. {self.again}. {len(self.references)}." + "".join(f"{0 if i is None else i + 1}." for i in self.references)

    def want(self) -> str:
        wrong = [i for i in self.references if i is not None and i >= self.many]
        if wrong and self.again:
            return f"no place {wrong[0]}"
        met = [i for i in self.references if i is not None]
        return str(sum(round_ * len(met) + sum(met) for round_ in range(self.again)))


def compared(program: Program) -> list[str]:
    rng = random.Random(3750)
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
    two = [spot_of(row.text) for row in rows(r, tuple(names_of(plan)))[:2]]
    cases += [("all small texts", caller_of(r), t) for t in small(r, two)]
    # Three answers from each place, by the readers as they were and by both of this step
    lenient = [told(caller, read(t), 3) for _, caller, t in cases]
    strict = [strictly(caller, t, 3) for _, caller, t in cases]
    for letter, want in (("v", lenient), ("qv", lenient), ("H", strict), ("qH", strict)):
        same([f"{letter} 3. {asking(caller.request)} {t}" for _, caller, t in cases], want)
    columns = ("texts", "taken by both", "taken by CA34T's reader alone", "no place", "more than one reference to no place", "no place and a fault of the form besides", "other header or malformed")
    total: Counter[str] = Counter()
    for (_, _, t), a, b in zip(cases, lenient, strict, strict=True):
        m = read(t)
        total["texts"] += 1
        total["taken by both"] += not refused(a) and a == b
        total["taken by CA34T's reader alone"] += not refused(a) and b == "other form"
        total["no place"] += a.startswith("no place")
        total["other header or malformed"] += refused(a) and not a.startswith("no place")
        if m is not None and a.startswith("no place"):
            total["more than one reference to no place"] += sum(i is not None and i >= len(m.spots) for i in m.references) > 1
            total["no place and a fault of the form besides"] += len(set(m.spots)) < len(m.spots) or not {*range(len(m.spots))} <= {*m.references}
    # All references of up to three to up to five places, and others to up to 70
    alone = [Alone(many, 2, references) for many in range(6) for amount in range(4) for references in itertools.product((None, *range(many + 2)), repeat=amount)]
    for _ in range(3000):
        many = rng.randrange(1, 71)
        alone.append(Alone(many, rng.randrange(4), tuple(rng.choice((None, rng.randrange(many), rng.randrange(many), many + rng.randrange(2) * rng.randrange(9) if rng.randrange(20) == 0 else 0)) for _ in range(rng.randrange(40)))))
    for way in ("ar", "qr"):
        same([x.line(way) for x in alone], [x.want() for x in alone])
    refusals = sum(x.want().startswith("no") for x in alone)
    malformed = ["qv", "qx 1. 1.", f"qH 1. {asking(cases[0][1].request)}", "qr 1. 1.", "ar 1. 1. 2.0.", "qr 1.x 1. 0."]
    if answered := [got for got in said(malformed) if got != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    if not all(total[c] for c in columns) or not refusals:
        fail(f"the cases are too weak: {total}")
    return [f"compared: {len(cases)} texts. CA34T's reader and CA36N's strict one, each as it was and with the tree", " | ".join(columns), " | ".join(str(total[c]) for c in columns),
            f"following references alone: {len(alone)} lists of references to 0 to 70 places, in {refusals} of them one to no place. Along the list and in the tree",
            f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Texts for a plan with 128 blocks and 64 equal bits in front of each name

@dataclass(frozen=True)
class Load:
    name: str
    caller: Caller
    shared: Shared


def loads() -> Iterator[Load]:
    rng = random.Random(3751)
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

    def load(name: str, amount: int, references: Iterable[int]) -> Load:
        return Load(name, caller, a_shared(VERSION, r, tuple(found[:amount]), tuple(references)))
    for amount in (16, 256, 1024, 2048):
        yield load(f"{amount} places, each once", amount, range(amount))
    yield load("1024 places, the last one first", 1024, reversed(range(1024)))
    yield load("64 places, each 64 times", 64, [*range(64)] * 64)
    yield load("1024 places, each 8 times", 1024, [*range(1024)] * 8)
    yield load("1024 places, and at last a reference to no place", 1024, [*range(1024), 1024])
    yield load("1024 places, and only the last one is needed, 1024 times", 1024, [1023] * 1024)
    yield load("1024 places, and only the first one is needed, once", 1024, [0])


@dataclass(frozen=True)
class Run:
    name: str
    way: str
    line: str
    want: str


READERS: Final = (("CA34T: list", "v"), ("CA34T: tree", "qv"), ("strict: list", "H"), ("strict: tree", "qH"))


def runs() -> Iterator[Run]:
    for x in loads():
        t = text(x.shared)
        lenient, strict = told(x.caller, x.shared, 1), strictly(x.caller, t, 1)
        for way, letter in READERS:
            yield Run(x.name, way, f"{letter} 1. {asking(x.caller.request)} {t}", lenient if letter.endswith("v") else strict)


def alone_runs() -> Iterator[Run]:
    """About as much work for each size"""
    for many in (1, 2, 4, 8, 12, 16, 24, 32, 64, 256, 1024):
        for what, references in (("each once", tuple(range(many))), ("the last one alone", (many - 1,)), ("the first one alone", (0,))):
            x = Alone(many, 2 ** 18 // many, references)
            for way, letter in (("list", "ar"), ("tree", "qr")):
                yield Run(f"alone: {many} places, {what}, {x.again} times", way, x.line(letter), x.want())


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps along the list (at) and in the tree (fetch), entries joined when the tree is made (two-by-two), and places whose reply is worked out (activated)",
             "request | places | references | reply | way | at | fetch | two-by-two | activated"]
    sizes = {x.name: (len(x.shared.spots), len(x.shared.references)) for x in loads()}
    for run in runs():
        answer, ticks = program.work(run.line)
        if answer.strip() != run.want:
            fail(f"{run.name}, {run.way}: {answer[:2000]}; expected {run.want[:2000]}")
        tree_, short = program.functions(ticks, "CA37N.Places"), run.want if refused(run.want) or run.want == "other form" else "taken"
        lines.append(" | ".join(map(str, [run.name, *sizes[run.name], short, run.way, program.functions(ticks, "CA34T.Once").get("at", 0), tree_.get("fetch", 0), tree_.get(chr(39).join(("two", "45", "by", "45", "two")), 0),
                                          program.functions(ticks, "CA34T.Program").get(chr(39).join(("from", "45", "place")), 0)])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------

LIMIT: Final = 120.0


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan = [("start and stop", "-", "", ""), *((run.name, run.way, run.line, run.want) for run in [*runs(), *alone_runs()])]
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
