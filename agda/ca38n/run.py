#!/usr/bin/env python3
"""Step CA38N: CA34T's decoder by its stages, and one that doesn't write the text again (doc/reports/REPORT-CA38N.md). The replies, and what is refused, are compared with an
account in Python and with the readers as they were: for all small texts, for texts of the writer, for others that say the same, for changed ones, and for misspelled
ones with tables in other numbers and with huge numbers. Then the work is counted, and both readers and each stage are timed. Run by hand; the study's check covers
agda/clients/CA38N and agda/test/refused/CA38N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38n/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38n/run.py record'         the same, but write agda/ca38n/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38n/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38n/run.py pairs 21 FILE'  the strict reader with both decoders, side by side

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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38n" / "recorded.txt"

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
    sys.exit(f"ca38n: {message}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca38n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca38n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return program_at(root / "out" / "Main", root / "ca38n" / ".hpc")


strictly: Callable[[Caller, str, int], str] = before.strictly       # by writing the one form and comparing
small: Callable[[Request, Sequence[Spot]], Iterator[str]] = before.small


# ---------------------------------------------------------------------------------------------------------------------

HUGE: Final = 10 ** 30 + 7


def spoiled(rng: random.Random, t: str) -> Iterator[tuple[str, str]]:
    """Texts that say the same in other symbols or numbers, or something huge. The account reads them by itself."""
    numbers = t.split(".")[:-1]

    def put(at: int, number: str) -> str:
        return "".join(f"{n}." for n in (*numbers[:at], number, *numbers[at + 1:]))
    last = len(numbers) - 1
    yield "a needless 0 in the first number", put(0, f"0{numbers[0]}")
    yield "a needless 0 in the last number", put(last, f"0{numbers[last]}")
    at = rng.randrange(len(numbers))
    yield "needless 0s in any number", put(at, "0" * rng.randrange(1, 4) + numbers[at])
    yield "a number left out, and its end kept", put(at, "")
    yield "the last end left out", t[:-1]
    yield "one end more", t + "."
    yield "the size of the plan too large", put(1, str(int(numbers[1]) + rng.randrange(1, 4)))
    yield "the size of the plan huge", put(1, str(HUGE))
    yield "the size of the plan too small", put(1, str(int(numbers[1]) - 1))
    yield "the version huge", put(0, str(HUGE))
    yield "any number huge", put(at, str(HUGE))
    yield "the last number huge", put(last, str(HUGE))
    yield "the last number huge, and a needless 0 in any", "".join(f"{n}." for n in ("0" * (i == at) + (str(HUGE) if i == last else n) for i, n in enumerate(numbers)))


def compared(program: Program) -> list[str]:
    rng = random.Random(3850)

    def said(requests: list[str]) -> list[str]:
        """A new process for each few requests, four at once"""
        parts = [requests[at:at + 500] for at in range(0, len(requests), 500)]
        with ThreadPoolExecutor(4) as pool:
            return [got.strip() for answers in pool.map(program.ask, parts, (program.path.parent / f"part{i}.tix" for i in range(len(parts)))) for got in answers]

    cases: list[tuple[str, Caller, str]] = []
    # Every 16th of CA34T's requests, since each gives about 30 texts
    for c in itertools.islice(cases_of(rng), 0, None, 16):
        r = c.caller.request
        found = rows(r, c.ask.keys)
        pool = [rng.randrange(len(found) + 2) for _ in range(rng.randrange(1, 9))]
        s = shared(r, (spot_of(found[n].text) if n < len(found) else None for n in (rng.choice(pool) for _ in range(rng.randrange(14)))))
        cases.append(("as CA34T writes it", c.caller, text(s)))
        cases += [("says the same in another order, or with more places", c.caller, text(o)) for _, o in others(rng, s)]
        cases += [("another text: cut off, changed or another caller's", caller, t) for _, caller, t in changes(rng, c.caller, s)]
        cases += [(what, c.caller, t) for what, t in spoiled(rng, text(s))]
    plan = tree(1, 2)
    r = requested(9, (), plan)
    two = [spot_of(row.text) for row in rows(r, tuple(names_of(plan)))[:2]]
    cases += [("all small texts", caller_of(r), t) for t in small(r, two)]
    # Three answers from each place, by the readers as they were and with the faster decoder
    lenient = [told(caller, read(t), 3) for _, caller, t in cases]
    strict = [strictly(caller, t, 3) for _, caller, t in cases]
    for letter, want in (("qv", lenient), ("fv", lenient), ("qH", strict), ("fH", strict)):
        requests = [f"{letter} 3. {asking(caller.request)} {t}" for _, caller, t in cases]
        for request, w, got in zip(requests, want, said(requests), strict=True):
            if got != w:
                fail(f"{request}: the program prints {got!r}; expected {w!r}")
    columns = ("texts", "taken by both", "other form", "no place", "malformed", "other version", "other plan", "other run")
    total: dict[str, Counter[str]] = {what: Counter() for what, _, _ in cases}
    for (what, _, _), a, b in zip(cases, lenient, strict, strict=True):
        kind = "no place" if a.startswith("no place") else a if refused(a) else "taken by both" if a == b else "other form"
        if kind not in columns:
            fail(f"what is {a}?")
        total[what]["texts"] += 1
        total[what][kind] += 1
    malformed = ["fv", "fx 1. 1.", f"fH 1. {asking(cases[0][1].request)}", f"st 11. 1. {asking(cases[0][1].request)} 1.", "st 1. 1. 2."]
    if answered := [got for got in said(malformed) if got != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    both = sum(total.values(), Counter[str]())
    if not all(both[c] for c in columns):
        fail(f"the cases are too weak: {both}")
    return [f"compared: {len(cases)} texts. CA34T's reader and CA36N's strict one, each with the decoder as it was and with the faster one. What the lenient one says, and if only it takes the text",
            " | ".join(("kind", *columns)), *(" | ".join((what, *(str(c[x]) for x in columns))) for what, c in (*total.items(), ("all", both))), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Texts for a plan with 128 blocks and 64 equal bits in front of each name

@dataclass(frozen=True)
class Load:
    name: str
    caller: Caller
    text: str


def loads() -> Iterator[Load]:
    rng = random.Random(3751)                            # CA37N's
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

    def of(amount: int, references: Iterable[int]) -> str:
        return text(a_shared(VERSION, r, tuple(found[:amount]), tuple(references)))
    for amount in (0, 1, 16, 256, 1024):
        yield Load(f"{amount} places, each once", caller, of(amount, range(amount)))
    yield Load("64 places, each 64 times", caller, of(64, [*range(64)] * 64))
    yield Load("1024 places, each 8 times", caller, of(1024, [*range(1024)] * 8))
    yield Load("1024 places, and at last a reference to no place", caller, of(1024, [*range(1024), 1024]))
    whole = of(1024, range(1024))
    numbers = whole.split(".")[:-1]

    def joined(ns: Iterable[str]) -> str:
        return "".join(f"{n}." for n in ns)
    yield Load("the same 1024, a needless 0 in the first number", caller, f"0{whole}")
    yield Load("the same 1024, a needless 0 in the last number", caller, joined((*numbers[:-1], f"0{numbers[-1]}")))
    yield Load("the same 1024, the last end left out", caller, whole[:-1])
    yield Load("the same 1024, the size of the plan too large", caller, joined((numbers[0], str(int(numbers[1]) + 1), *numbers[2:])))
    yield Load("the same 1024, the size of the plan too small", caller, joined((numbers[0], "1", *numbers[2:])))
    yield Load("the same 1024, another version", caller, joined(("2", *numbers[1:])))
    yield Load("the same 1024, a version of 2,000 digits", caller, joined(("7" * 2000, *numbers[1:])))


@dataclass(frozen=True)
class Run:
    name: str
    way: str
    line: str
    want: str


READERS: Final = (("lenient: as it was", "qv"), ("lenient: faster", "fv"), ("strict: as it was", "qH"), ("strict: faster", "fH"))


def runs() -> Iterator[Run]:
    for x in loads():
        lenient, strict = told(x.caller, read(x.text), 1), strictly(x.caller, x.text, 1)
        for way, letter in READERS:
            yield Run(x.name, way, f"{letter} 1. {asking(x.caller.request)} {x.text}", lenient if letter.endswith("v") else strict)


STAGES: Final = ("the text", "read as numbers", "the value", "its numbers again", "written as a text", "compared", "the decoder as it was", "and the header", "the spelling", "the header tested", "the faster decoder")
STAGED: Final = ("256 places, each once", "1024 places, each once", "64 places, each 64 times")


def stage_runs(program: Path) -> Iterator[Run]:
    """Each stage with one pass over what it made, and with two. What is printed is a sum of all numbers, and it is only compared from run to run."""
    for x in loads():
        if x.name in STAGED:
            for k, stage in enumerate(STAGES):
                for passes in (1, 2):
                    line = f"st {k}. {passes}. {asking(x.caller.request)} {x.text}"
                    yield Run(f"stage: {stage}, {x.name}", "one pass" if passes == 1 else "two passes", line, subprocess.run([str(program)], input=line + "\n", capture_output=True, text=True, check=True).stdout.strip())


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: digits written, symbols looked at for the spelling, and numbers compared",
             "request | symbols | reply | way | digits | spelling | numbers compared"]
    sizes = {x.name: len(x.text) for x in loads()}
    for run in runs():
        answer, ticks = program.work(run.line)
        if answer.strip() != run.want:
            fail(f"{run.name}, {run.way}: {answer[:2000]}; expected {run.want[:2000]}")
        spelled, short = program.functions(ticks, "CA38N.Spelled"), run.want if refused(run.want) or run.want == "other form" else "taken"
        lines.append(" | ".join(map(str, [run.name, sizes[run.name], short, run.way, program.functions(ticks, "CA22B.Text").get("digits", 0),
                                          sum(n for f, n in spelled.items() if f in ("well'45'spelled", "after'45'zero", "inside")), program.functions(ticks, "CA38N.Decoder").get("begins", 0)])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------

LIMIT: Final = 120.0


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan = [("start and stop", "-", "", ""), *((run.name, run.way, run.line, run.want) for run in [*runs(), *stage_runs(program)])]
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
    # How much is live doesn't depend on the time, so these slow runs go side by side.
    with ThreadPoolExecutor(4) as pool:
        most = list(pool.map(lambda p: once(program, p[2], p[3], "-G1", "-A64k", "-F0.1")[1], plan))
    for (name, way, _, _), times, bytes_, seen in zip(plan, taken, allocated, most, strict=True):
        print(f"{name} | {way} | {statistics.median(times):.1f} ({min(times):.1f}-{max(times):.1f}) | {bytes_ / 1e6:.1f} | {int(seen['max_bytes_used']) / 1e6:.2f}")


PAIRED: Final = ("16 places, each once", "256 places, each once", "1024 places, each once", "1024 places, each 8 times", "1024 places, and at last a reference to no place", "the same 1024, another version")


def paired(program: Path, rounds: int, raw: Path) -> None:
    """The strict reader alone. Both decoders read a text one right after the other, in alternating order, so that a slow moment of the machine hits both."""
    taken: dict[str, list[tuple[float, float]]] = {name: [] for name in PAIRED}
    strict = [run for run in runs() if run.way.startswith("strict")]
    plan = [(name, tuple(run for run in strict if run.name == name)) for name in PAIRED]
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "as it was, ms", "faster, ms"])
        for turn in range(rounds + 1):
            for name, two in plan:
                before, after = (once(program, run.line, run.want)[0] for run in two) if turn % 2 else reversed([once(program, run.line, run.want)[0] for run in reversed(two)])
                if turn:
                    taken[name].append((before, after))
                    table.writerow([turn, name, f"{before:.3f}", f"{after:.3f}"])
    print(f"strict reader, pairs: one warm-up, then {rounds} rounds, the order alternating")
    print("request | as it was ms: median (range) | faster ms: median (range) | faster by the pair: median of the quotient (its middle half) | pairs in which it was faster")
    for name, pairs in taken.items():
        a, b = [x for x, _ in pairs], [y for _, y in pairs]
        low, middle, high = statistics.quantiles([y / x for x, y in pairs], n=4)
        print(f"{name} | {statistics.median(a):.1f} ({min(a):.1f}-{max(a):.1f}) | {statistics.median(b):.1f} ({min(b):.1f}-{max(b):.1f}) | {middle:.3f} ({low:.3f}-{high:.3f}) | {sum(y < x for x, y in pairs)} of {len(pairs)}")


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
        case ["pairs", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                paired(build(Path(name), "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
