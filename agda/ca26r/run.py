#!/usr/bin/env python3
"""Step CA26R: a client that waits for an answer, inspects within one allowance for all calls and serves from scoped records, compiled,
checked against an account that shares no code with the program, and measured (doc/reports/REPORT-CA26R.md). Run by hand; the study's
check covers agda/clients/CA26R and agda/test/refused/CA26R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26r/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26r/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26r/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26r/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26r/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca26r/run.py saved                                                      by the account alone: inspections and entries
    python3 agda/ca26r/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a program is
run is step CA10F's, how its memory is read is CA13B's, and the ways of the trees are listed by the accounts of CA24N and CA25N.
"""
import csv
import importlib.util
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
b: Final = landed("ca13b")
f: Final = b.f
d: Final = landed("ca24n")
e: Final = landed("ca25n")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26r: {message}")


Budget = tuple[int, int]           # looks and comparisons
PLENTY: Final[Budget] = (1000000, 1000000)
ALL: Final = 1000000000


@dataclass(frozen=True)
class Request:
    engine: str        # g, a, o, s; w, 0, 1, 2 or 8
    after: str         # - for the first four; s, p, S or P
    query: str         # l, c, t, e, r, d, v or x
    more: str          # c, r or f
    p: int
    n: int
    j: int = ALL       # the client goes on only from first numbers up to this one
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # 1, 2, s, l, v, u or z
    calls: int = 1
    times: int = 1
    allowance: Budget = (0, 0)
    most: Budget = (0, 0)

    def text(self) -> str:
        return f"{self.engine}{self.after}{self.query}{self.more}{self.before}{self.demand} {self.p} {self.n} {self.j} {self.calls} {self.times} " + " ".join(map(str, self.allowance + self.most))


OURS: Final = "w0128"

# ---------------------------------------------------------------------------------------------------------------------
# The account. The ways of both trees are listed and joined. What an inspection takes is worked out from the list of all nodes in
# the reached parts, and not by walking with a budget. What happens is told from the answers below each success.

Key = tuple[str, int]
Past = dict[Key, bool]


def both(query: str, p: int) -> tuple[list, list]:
    return e.both(query, p) if query in "vx" else d.both(query, p)


def decided(query: str, p: int, before: str) -> Past:
    steps = both(query, p)[0][0][0]
    return {steps[0][0]: before == "1"} if before != "n" and steps else {}


@dataclass(frozen=True)
class Success:
    answers: tuple[tuple[int, int], ...]
    entries: int                   # of the record in scope
    scope: tuple                   # the way up to the last decision on a key of the second tree


def reach(ways: list, past: Past, n: int, depth: int = 0) -> list[Key | None]:
    """The nodes that a search with n units can come to, in the order of reading: a key, or None for an end. A split on a decided
    key is there with one side failed, and one that can't be paid for with both."""
    if not ways or len(ways[0][0]) == depth:
        return [None]
    key = ways[0][0][depth][0]
    sides = [[w for w in ways if w[0][depth][1] == bit] for bit in (False, True)]
    if key in past:
        return [key, *(x for bit in (False, True) for x in (reach(sides[bit], past, n, depth + 1) if past[key] == bit else [None]))]
    if n == 0:
        return [key, None, None]
    return [key, *(x for bit in (False, True) for x in reach(sides[bit], {**past, key: bit}, n - 1, depth + 1))]


@cache
def account(query: str, more: str, p: int, n: int, j: int, before: str) -> tuple[str, list[Success]]:
    """The status of a call, and its successes"""
    first, second = both(query, p)
    past = decided(query, p, before)
    theirs = {key for key in reach(second, past, n) if key}
    cut, found = False, []
    for way in first:
        if (after := d.joined(way, past)) is None:
            continue
        own = list(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        noted = [i + 1 for i, (key, _) in enumerate(own) if key in theirs]
        scope = own[:noted[-1]] if noted else []
        known = past | {key: bit for key, bit in scope if key in theirs}
        entries = sum(1 for other in second if (end := d.joined(other, known)) is not None and len(end) - len(known) <= n - len(scope))
        answers: list[tuple[int, int]] = []
        for other in second:
            if (end := d.joined(other, after)) is None:
                continue
            x, y, left = way[1], other[1], n - (len(end) - len(past))
            if left < 0:
                cut = True
            elif x > j or more == "f":
                pass
            elif more == "r":
                answers.append((2 * x, 2 * y))        # the pair again, under its own decisions: no cost, one answer
            elif left:
                answers += [(x + y, 0), (x + y, 1)]
            else:
                cut = True
        found.append(Success(tuple(answers), entries, tuple(scope)))
    return "cut" if cut else "exhausted", found


@cache
def needs(query: str, p: int, n: int, before: str) -> tuple[int, tuple[int, ...], bool]:
    """The nodes of the first tree, the comparisons for each node of the second one that is reached, and whether a common key ends it"""
    past = decided(query, p, before)
    first, second = (reach(ways, past, n) for ways in both(query, p))
    known = [key for key in reversed(first) if key]
    each: list[int] = []
    for key in second:
        if key in known:
            return len(first), (*each, known.index(key) + 1), True
        each.append(len(known) if key else 0)
    return len(first), tuple(each), False


def tested(first: int, each: tuple[int, ...], shared: bool, looks: int, compares: int) -> tuple[str, Budget]:
    """The finding, and what it takes"""
    if compares == 0:
        return "unknown", (0, 0)
    if first > looks:
        return "unknown", (looks, 0)
    taken = 0
    for place, need in enumerate(each, first + 1):
        if place > looks:
            return "unknown", (looks, taken)
        if taken + need > compares:
            return "unknown", (place, compares)
        taken += need
    return ("common" if shared else "apart"), (first + len(each), taken)


@dataclass(frozen=True)
class Told:
    """One call of this step's client"""
    events: tuple[int | Budget, ...]        # so many answers, or an inspection and what it used
    finding: str | None
    served: int                             # the place of the first success that is served after the inspection


def told(r: Request) -> tuple[Told, ...]:
    _, successes = account(r.query, r.more, r.p, r.n, r.j, r.before)
    patience = ALL if r.engine == "w" else int(r.engine)
    left, calls = r.allowance, []
    for _ in range(r.calls):
        events: list[int | Budget] = []
        seen, finding, served = False, None, len(successes)
        for place, success in enumerate(successes):
            if finding is None and (seen or place == patience):
                given = (min(left[0], r.most[0]), min(left[1], r.most[1])) if r.after in "SP" else left
                finding, used = tested(*needs(r.query, r.p, r.n, r.before), *given)
                left, served = (left[0] - used[0], left[1] - used[1]), place
                events.append(used)
            events.append(len(success.answers))
            seen = seen or bool(success.answers)
        calls.append(Told(tuple(events), finding, served))
    return tuple(calls)


def made(r: Request) -> tuple[int, int, int]:
    """In one round: the inspections, and the records that successes use, with their entries. The account says it, not the program."""
    _, successes = account(r.query, r.more, r.p, r.n, r.j, r.before)
    if r.engine == "s":
        used = successes[1:]
        scopes = {s.scope: s.entries for s in used}
        return 0, r.calls * len(scopes), r.calls * sum(scopes.values())
    inspections = records = entries = 0
    alone = sum(1 for _ in both(r.query, r.p)[1])     # without a common key, and with fuel enough
    for call in told(r):
        inspections += call.finding is not None
        if call.finding == "apart":
            records, entries = records + 1, entries + alone
        elif call.finding == "common" or call.finding and r.after in "sS":
            scopes = {s.scope: s.entries for s in successes[call.served:]}
            records, entries = records + len(scopes), entries + sum(scopes.values())
    return inspections, records, entries


NOT: Final = "not a request\n"


def expected(r: Request) -> str:
    how, successes = account(r.query, r.more, r.p, r.n, r.j, r.before)
    answers = [x for s in successes for x in s.answers]
    match r.demand:
        case "z":
            return ("".join(f"{s.entries} " for s in successes) + way_ends(r) + "\n") * r.calls * r.times if r.engine == "s" else NOT
        case "v":
            return NOT if r.engine not in OURS else "".join("".join("." * x if isinstance(x, int) else f"?{x[0]},{x[1]} " for x in call.events) + f" {how}\n" for call in told(r)) * r.times
        case "u":
            used = [x for call in told(r) for x in call.events if not isinstance(x, int)] if r.engine in OURS else []
            return NOT if r.engine not in OURS else f"{sum(x for x, _ in used)},{sum(y for _, y in used)}\n" * r.times
        case "l":
            return ("".join(f"{x},{y} " for x, y in answers) + how + "\n") * r.calls * r.times
        case "1" | "2":
            how, answers = "exhausted", (answers * min(r.calls, 2))[:int(r.demand)]
        case _:
            answers = answers * r.calls
            how = how if r.calls * r.times else "exhausted"
    return f"{how} {r.times * len(answers)} {r.times * sum(x for x, _ in answers)} {r.times * sum(y for _, y in answers)}\n"


def way_ends(r: Request) -> str:
    """The status of the first tree alone"""
    past = decided(r.query, r.p, r.before)
    lengths = [len(after) - len(past) for way in both(r.query, r.p)[0] if (after := d.joined(way, past)) is not None]
    return "cut" if any(x > r.n for x in lengths) else "exhausted"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca26r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca26r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    # `v 1`: the line is 3 2 1 0, with 7 nodes and 3 keys. The other tree has 3 nodes and one key, and the numbers 0 and 1.
    "wsvcnl 1 9 9 1 1 90 90 0 0": "3,0 3,1 4,0 4,1 2,0 2,1 3,0 3,1 1,0 1,1 2,0 2,1 0,0 0,1 1,0 1,1 exhausted\n",
    "wsvcnv 1 9 9 2 1 90 90 0 0": "....?10,3 ............ exhausted\n....?10,3 ............ exhausted\n",
    "wsvcnv 1 9 9 3 1 15 90 0 0": "....?10,3 ............ exhausted\n....?5,0 ............ exhausted\n....?0,0 ............ exhausted\n",
    "wpvcnv 1 9 9 2 1 90 5 0 0": "....?10,3 ............ exhausted\n....?8,2 ............ exhausted\n",
    "wSvcnv 1 9 9 2 1 90 90 8 2": "....?8,2 ............ exhausted\n....?8,2 ............ exhausted\n",
    "wsvcnv 1 9 0 1 1 90 90 0 0": ".... exhausted\n", "1svcnv 1 9 0 1 1 90 90 0 0": "?10,3 .... exhausted\n", "2svcnv 1 9 0 1 1 90 90 0 0": "?10,3 .... exhausted\n",
    "8svcnv 1 9 0 1 1 90 90 0 0": ".... exhausted\n", "0svcnv 1 9 9 1 1 90 90 0 0": "?10,3 ................ exhausted\n", "wsvfnv 1 9 9 1 1 90 90 0 0": " exhausted\n", "2svfnv 1 9 9 1 1 90 90 0 0": "?10,3  exhausted\n",
    "wsvcnu 1 9 9 3 1 15 90 0 0": "15,3\n", "wsvcnu 1 9 0 3 1 15 90 0 0": "0,0\n", "wsvcn1 1 9 0 3 2 15 90 0 0": "exhausted 2 0 0\n", "0pvrns 1 9 0 3 2 15 90 0 0": "exhausted 12 0 12\n",
    # `x 1` has the line's top key at its last end. Three nodes of it are read, and the line's keys are compared from the deepest up
    "wsxcnv 1 9 9 1 1 90 90 0 0": "....?10,6 ............ exhausted\n",
    "s-vcnz 1 9 9 1 1 0 0 0 0": "2 2 2 2 exhausted\n", "s-ecnz 1 9 9 1 1 0 0 0 0": "2 2 2 2 exhausted\n", "s-tcnz 1 9 9 1 1 0 0 0 0": "2 1 exhausted\n",
    "wslcnl 1 3 1 1 1 0 0 0 0": "1,0 1,1 0,0 0,1 cut\n", "wslrnl 1 2 1 1 1 9 9 0 0": "2,0 0,0 cut\n", "2pcfnl 1 2 1 1 1 9 9 0 0": "cut\n", "o-crnl 1 3 1 1 1 0 0 0 0": "2,2 2,0 0,2 0,0 0,0 exhausted\n",
    "w-vcnl 1 9 9 1 1 0 0 0 0": NOT, "asvcnl 1 9 9 1 1 0 0 0 0": NOT, "a-vcnv 1 9 9 1 1 0 0 0 0": NOT, "a-vcnz 1 9 9 1 1 0 0 0 0": NOT, "3svcnl 1 9 9 1 1 0 0 0 0": NOT, "wsqcnl 1 9 9 1 1 0 0 0 0": NOT, "wsvcnl 1 9 9 1 1 0 0 0": NOT}

ALLOWANCES: Final[tuple[Budget, ...]] = ((0, 0), (9, 0), (0, 9), (6, 9), (12, 3), (25, 7), (45, 30), PLENTY)
MOSTS: Final[tuple[Budget, ...]] = ((0, 5), (8, 2), (14, 40))


def small() -> list[Request]:
    """A fixed sample of all small requests, half of them for this step's engines"""
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 4, 6, 9)] + [(3, 4), (3, 7), (3, 12)]
    places = [Request("a", "-", q, m, p, n, j, before) for p, n in sizes for q in "lcterdvx" for before in "n01" for m, j in (("c", ALL), ("r", ALL), ("f", ALL), ("c", p // 2), ("r", 0), ("c", 0))]
    pick = random.Random(26)
    ours = [replace(r, engine=w, after=a, demand=x, calls=c, allowance=m, most=o) for r in pick.sample(places, 1600) for w in OURS for a in "spSP" for m in pick.sample(ALLOWANCES, 2)
            for o in (pick.sample(MOSTS, 1) if a in "SP" else ((0, 0),)) for x, c in (("l", 3), ("v", 3), (pick.choice("su12"), pick.choice((0, 1, 2))))][::4]
    others = [replace(r, engine=w, demand=x, calls=2) for r in pick.sample(places, 1600) for w in "gaos" for x in "l1sz" if x != "z" or w == "s"][::2]
    return ours + others


def wrong(program: Path, only_ours: bool = False) -> list[str]:
    work = {r.text(): expected(r) for r in small() if not only_ours or r.engine in OURS} | BY_HAND

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [d for d in pool.map(differs, work.items()) if d]


def check(program: Path) -> None:
    found = wrong(program)
    if found:
        fail(f"{len(found)} differ, first {found[0]}")
    print(f"compared: {len({r.text() for r in small()} | set(BY_HAND))} requests, {len(BY_HAND)} of them with results written by hand; none differs", flush=True)


# Each replaces a part of a copy of the sources: the module, the part and what is put there. The proofs are taken out of the copy,
# since they would refuse these programs.
FAULTS: Final = (
    ("nothing is changed, only the proofs are gone", "Program", "", ""),
    ("each call has the whole allowance", "Client", "serve j m λ q m → yield (over q) (calls m js)", "serve j m λ q _ → yield (over q) (calls m js)"),
    ("only the first success is waited for", "Waits", "= until always s (plain", "= until (only zero) s (plain"),
    ("an inspection that didn't end counts as `no common key`", "Client", "way-for (no-looks _)    = unknown-way unknown", "way-for (no-looks _)    = alone-way"),
    ("a cut of a success that was waited for is forgotten", "Waits", "until w s (done q)    m next = wait w s q m next", "until w s (done q)    m next = wait w s exhausted m next"),
    ("there is an inspection after the last success", "Waits", "after (done s)    p m next = next (both p s) m", "after (done s)    p m next = begin (look m) (done s) p next"),
    ("the limit for one inspection is forgotten", "Program", "rules 'S' m = just (at-most m , scoped)", "rules 'S' m = just (whole , scoped)"))
BILLS: Final = """
bills : {C : Set} → Run C → List Purse
bills (yield (answer _) s)    = bills s
bills (yield (inspected b) s) = b ∷ bills s
bills (yield (over _) s)      = bills s
bills (done _)                = []
"""


def fault(name: str, module: str, line: str, instead: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        sources = {m: root / "clients" / "CA26R" / f"{m}.agda" for m in ("Waits", "Client", "Program")}
        for m, end in (("Waits", "-" * 72 + "\n-- 1. "), ("Client", "-" * 72 + "\n-- The answers")):
            text = sources[m].read_text()
            if text.count(end) != 1:
                fail(f"{m} has no single place where its proofs begin")
            sources[m].write_text(text.split(end)[0] + (BILLS if m == "Waits" else ""))
        sources["Program"].write_text(sources["Program"].read_text().replace("open import CA26R.Waits hiding (shown)", "open import CA26R.Waits"))
        text = sources[module].read_text()
        if line and text.count(line) != 1:
            fail(f"the place to change isn't there once: {line}")
        sources[module].write_text(text.replace(line, instead) if line else text)
        found = wrong(build(root), True)               # the other engines aren't changed
    if bool(found) != bool(line):
        fail(f"{'not noticed' if line else 'differs without a change'}: {name}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
Engine = tuple[str, str, Budget, Budget]
BEFORE: Final[tuple[Engine, ...]] = tuple((x, "-", (0, 0), (0, 0)) for x in "gaos")
FULL: Final[tuple[Engine, ...]] = tuple((w, a, PLENTY, (0, 0)) for w in "w20" for a in "s")
NONE: Final[tuple[Engine, ...]] = tuple((w, a, (0, 0), (0, 0)) for w in "w20" for a in "sp")


def asking(engines: tuple[Engine, ...], query: str, more: str, p: int, n: int, first: int, every: int, j: int = ALL, calls: int = 1) -> list[Request]:
    """The first answer, `first` times, and all answers, `every` times"""
    return [R(x, a, query, more, p, n, j, "n", demand, calls, times, m, o) for demand, times in (("1", first), ("s", every)) if times for x, a, m, o in engines]


EVERY: Final = BEFORE + FULL + NONE
PLAN: Final = [
    *asking(EVERY, "l", "c", 40, 200, 40, 2),            # no common key
    *asking(EVERY, "l", "c", 40, 200, 4, 2, 0),          # the same, and the client goes on from the last first number only
    *asking(EVERY, "c", "c", 40, 200, 40, 2),            # one shared draw
    *asking(EVERY, "c", "c", 40, 200, 10, 2, 0),         # the same, and only the 41 last successes of 861 give an answer
    *asking(EVERY, "c", "f", 40, 200, 0, 2),             # the same, and none does
    *asking(EVERY, "t", "c", 60, 200, 0, 4),             # every decision is on a common key, so no record serves twice
    *asking(EVERY, "t", "c", 60, 200, 0, 4, 0),          # the same, and only the last success gives an answer
    *asking(EVERY, "x", "c", 9, 99, 0, 4),               # the common key is the last one of a large tree
    *asking((*BEFORE, *((w, a, m, o) for a in "sp" for w, m, o in (("w", PLENTY, (0, 0)), ("w", (1600, 1000000), (0, 0)), ("w", (0, 0), (0, 0))))), "l", "c", 20, 99, 0, 2, ALL, 8)]
MEMORY: Final = [replace(r, times=1) for r in PLAN if r.demand == "s" and r.query == "c" and r.more == "c"]


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {r: expected(r) for r in PLAN}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in PLAN if turn % 2 else reversed(PLAN):
                sample = f.run(program, r.text())
                if sample is None or sample.output != wanted[r]:
                    fail(f"'{r.text()}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {wanted[r]!r}")
                if turn:
                    table.writerow([turn, r.text(), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured: {len(PLAN)} requests, one warm-up and {samples} rounds, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | elapsed ms, median (range) | allocated MB")
    for request, rows in ((r.text(), groups[r.text()]) for r in PLAN):
        print(f"{request} | {b.spread([1000 * float(row['elapsed s']) for row in rows])} | {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def memory(program: Path) -> None:
    print("request | resident MiB, default flags | live MB, sampled | collections in that run")
    for r in MEMORY:
        resident, _ = b.peak(program, r.text(), expected(r))
        _, seen = b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        print(f"{r.text()} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


def saved() -> None:
    print("request | successes | without an answer | inspections | looks,comparisons | records used | their entries")
    for r in dict.fromkeys(replace(r, times=1) for r in PLAN if r.demand == "s" and r.engine in "s" + OURS):
        successes = account(r.query, r.more, r.p, r.n, r.j, r.before)[1]
        used = expected(replace(r, demand="u")).strip() if r.engine in OURS else "0,0"
        print(f"{r.text()} | {len(successes)} | {sum(not s.answers for s in successes)} | " + " | ".join(map(str, (made(r)[0], used, *made(r)[1:]))))


# ---------------------------------------------------------------------------------------------------------------------
# Counting calls in the compiled program

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather",), "CA22K.Condition": ("trimmed",), "CA13I.Keys": ("known",), "CA23K.Inspect": ("collect", "scan", "seek"), "CA23R.Streams": ("through",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca26r" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [x for q, m, p, j in (("l", "c", 12, ALL), ("l", "c", 12, 0), ("c", "c", 12, ALL), ("c", "c", 12, 0), ("c", "f", 12, ALL), ("t", "c", 12, ALL)) for x in asking(EVERY, q, m, p, 99, 1, 1, j)]:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=r.text() + "\n", cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(r):
                fail(f"'{r.text()}' differs")
            ticks = {m: [int(x) for x in xs.split(",")] for m, xs in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())}
        print(f"{r.text()} | " + " | ".join(str(ticks[m][k] if m in ticks else 0) for (m, _), k in places.items()))


def main() -> None:
    match sys.argv[1:]:
        case ["table", raw]:
            table_of(Path(raw))
            return
        case ["saved"]:
            saved()
            return
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "memory" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault, saved or table <raw.csv>")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        if sys.argv[1] == "count":
            count(root)
            return
        program = build(root)
        match sys.argv[1:]:
            case ["check"]:
                check(program)
            case ["memory"]:
                memory(program)
            case ["measure", rounds, raw]:
                check(program)
                measure(program, int(rounds), Path(raw))


if __name__ == "__main__":
    main()
