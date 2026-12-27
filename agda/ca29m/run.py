#!/usr/bin/env python3
"""Step CA29M: one limit for the entries of all live records and one for all visits, compiled, checked against an account that
shares no code with the program, and measured (doc/reports/REPORT-CA29M.md). Run by hand; the study's check covers
agda/clients/CA29M and agda/test/refused/CA29M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29m/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29m/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, every output compared
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29m/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29m/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29m/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca29m/run.py paid                                                       what the account says of the measured requests
    python3 agda/ca29m/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the ways of the two trees are listed by the
accounts of CA24N, CA27M and CA28M.
"""
import csv
import importlib.util
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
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
places: Final = landed("ca27m")
visits: Final = landed("ca28m")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29m: {message}")


BIG: Final = 1000000000


@dataclass(frozen=True)
class Request:
    engine: str        # f, a, s, e, b, m or k
    query: str         # l, c, t, e, r, d, n, y, o or z
    p: int
    n: int
    room: int = 0      # places. Only `e`, `m` and `k` look at them.
    work: int = 0      # visits. Only `b`, `m` and `k` look at them.
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # s, 1, l, t, h or o
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.room} {self.work} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. The ways of each tree are listed and joined, without a search. A node is what the ways through it have in common, so a
# record is made by going through the different beginnings of ways in order. What happens to records is read off the list of successes:
# each has a row of scopes, the starts of its way that end with a decision on a key of the second tree. The scopes that the
# next success doesn't have are over.

@cache
def both(query: str, p: int) -> tuple[list[visits.Way], list[visits.Way]]:
    if query == "z":
        return d.digits(p, "common", "x"), [(steps, None) for steps, _ in d.digits(p, "common", "y")]
    return visits.both(query, p) if query in "yo" else places.both(query, p)


@dataclass(frozen=True)
class Success:
    own: d.Steps
    scopes: tuple[int, ...]                  # where each of its scopes begins in `own`
    record: tuple[bool, ...]                 # the nodes that the innermost one's record visits, in order: is it an answer?


@dataclass(frozen=True)
class Account:
    status: str
    pairs: list[d.Pair]
    successes: list[Success]
    keys: int                                # the visits for the keys of the second tree
    first: int                               # so many successes come till the first pair is there


@cache
def account(query: str, p: int, n: int, before: str) -> Account:
    first, second = both(query, p)
    past: dict[object, bool] = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    reached = visits.nodes(second, past, n)
    theirs = {steps[len(node)][0] for steps, _ in second for node in (steps[:k] for k in range(len(steps))) if node in reached}
    answers = {steps for steps, value in second if value is not None}

    @cache
    def record(noted: d.Steps, left: int) -> tuple[bool, ...]:
        known = past | dict(noted)
        return tuple(node in answers for node in sorted(visits.nodes(second, known, left), key=lambda node: [bit for _, bit in node]))

    pairs: list[d.Pair] = []
    successes: list[Success] = []
    cut = False
    until: int | None = None
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        own = tuple(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        scopes = (0, *(k + 1 for k, (key, _) in enumerate(own) if key in theirs))
        successes.append(Success(own, scopes, record(tuple(step for step in own[:scopes[-1]] if step[0] in theirs), n - scopes[-1])))
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            bits = list(end.values())[len(past):]
            if len(bits) > n:
                cut = True
            elif other[1] is not None:
                pairs.append((way[1], other[1], n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
                until = until or len(successes)
    return Account("cut" if cut else "exhausted", pairs, successes, len(reached), until or len(successes))


@dataclass
class Scope:
    start: d.Steps
    state: int | None = None   # the entries of its record, or None
    lost: bool = False         # its record was given up


Note = tuple[str, int, int]    # what happened, entries, visits


def told(successes: list[Success], keys: int, room: int, work: int, early: bool) -> list[Note]:
    """What happens to the accounts, in order"""
    if keys > work:
        return [("=!", 0, work)]
    events: list[Note] = [("=", 0, keys)]
    work -= keys
    free = room
    open_: list[Scope] = []

    def close(scope: Scope) -> None:
        nonlocal free
        if scope.state is not None:
            events.append(("-", scope.state, 0))
            free += scope.state
            scope.state = None

    def make(scope: Scope, record: tuple[bool, ...]) -> None:
        nonlocal free, work
        taken = spent = 0
        how = "+"
        for answer in record:
            if spent == work:
                how = "?"
                break
            spent += 1
            if answer and taken == free:
                how = "!"
                break
            taken += answer
        events.append((how, taken, spent))
        work -= spent
        if how == "+":
            scope.state = taken
            free -= taken
        else:
            scope.lost = True

    for s in successes:
        starts = [s.own[:k] for k in s.scopes]
        while open_ and (len(open_) > len(starts) or open_[-1].start != starts[len(open_) - 1]):
            close(open_.pop())
        ends = [k - 1 for k in s.scopes[1:]] + [len(s.own)]
        last = [early and all(bit for _, bit in s.own[a:z]) for a, z in zip(s.scopes, ends)]
        open_ += map(Scope, starts[len(open_):])
        for scope, nobody_else in zip(open_[:-1], last):
            if nobody_else:
                close(scope)
        if open_[-1].state is None and not open_[-1].lost and not last[-1] and work:
            make(open_[-1], s.record)
    while open_:
        close(open_.pop())
    assert free == room
    return events


def sums(a: Account, room: int, work: int, early: bool = True) -> tuple[int, int, int]:
    """The most entries at one time, all visits, and those before the first pair"""
    events = told(a.successes, a.keys, room, work, early)
    live = most = 0
    for what, k, _ in events:
        most = max(most, live + (k if what != "-" else 0))
        live += {"+": k, "-": -k}.get(what, 0)
    return most, *(sum(c for _, _, c in part) for part in (events, told(a.successes[:a.first], a.keys, room, work, early)))


def written(note: Note) -> str:
    what, k, c = note
    return f"{what}{c}" if what in ("=", "=!") else f"-{k}" if what == "-" else f"{what}{k}/{c}"


def expected(r: Request) -> str:
    if (r.demand == "t" and r.engine not in "fmk") or (r.demand in "ho" and r.engine not in "mk"):
        return "not a request\n"
    a = account(r.query, r.p, r.n, r.before)
    how, found = a.status, a.pairs
    match r.demand:
        case "o":
            return (" ".join(map(written, told(a.successes, a.keys, r.room, r.work, r.engine == "m"))) + " end\n") * r.times
        case "h":
            return "{} {} {}\n".format(*sums(a, r.room, r.work, r.engine == "m")) * r.times
        case "l":
            return ("".join(f"{x},{y} " for x, y, _, _ in found) + how + "\n") * r.times
        case "t":
            return ("".join(f"{x},{y}:{left}:{bits} " for x, y, left, bits in found) + how + "\n") * r.times
        case "1":
            how, found = "exhausted", found[:1]
    return f"{how} {r.times * len(found)} {r.times * sum(x for x, *_ in found)} {r.times * sum(y for _, y, *_ in found)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca29m", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca29m"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    # One record in the other: the second tree has two groups of eight answers below one common key, which are 1 + 2 * 15 nodes. The outer
    # record visits them all. The inner one is below the common key and visits that and one group.
    "mnno 1 9 99 99 1": "=31 +16/31 -16 end\n", "mnno 1 9 15 99 1": "=31 !15/31 end\n", "mnno 1 9 99 61 1": "=31 ?15/30 end\n", "mnno 1 9 99 30 1": "=!30 end\n", "mnno 1 9 99 31 1": "=31 end\n", "mnno 1 9 0 99 1": "=31 !0/5 end\n",
    "mnnh 1 9 99 99 1": "16 62 62\n", "knno 1 9 99 99 1": "=31 +16/31 +8/16 -8 +8/16 -8 -16 end\n", "knno 1 9 23 99 1": "=31 +16/31 !7/16 !7/16 -16 end\n", "knno 1 9 23 77 1": "=31 +16/31 ?7/15 -16 end\n", "knno 1 9 16 78 2": "=31 +16/31 !0/5 !0/5 -16 end\n" * 2,
    "myno 1 3 0 99 1": "=3 +0/3 -0 end\n", "myno 1 3 99 5 1": "=3 ?0/2 end\n", "mynh 1 3 0 99 1": "0 6 6\n", "mznl 1 9 9 9 1": "exhausted\n", "mzno 1 9 0 99 1": "=7 +0/4 -0 +0/4 -0 end\n", "mzno 1 9 0 14 1": "=7 +0/4 -0 ?0/3 end\n",
    "mnns 0 3 5 99 1": "exhausted 8 0 28\n", "mnno 0 3 5 99 1": "=15 end\n", "bnns 0 3 0 9 1": "exhausted 8 0 28\n", "ecnl 1 2 0 0 1": "0,0 cut\n", "mcnl 1 2 0 0 1": "0,0 cut\n",
    "men1 1 3 0 9 2": "exhausted 2 0 0\n", "mdnt 1 2 1 9 1": "1,0:0:00 1,1:0:10 0,0:0:01 0,1:0:11 exhausted\n",
    "senh 1 3 9 9 1": "not a request\n", "aent 1 3 9 9 1": "not a request\n", "beno 1 3 9 9 1": "not a request\n", "xens 1 3 9 9 1": "not a request\n", "mxns 1 3 9 9 1": "not a request\n", "mexs 1 3 9 9 1": "not a request\n", "mens 1 3 9 9": "not a request\n"}


ENGINES: Final = "fasebmk"


def limits(query: str, p: int, n: int, before: str, early: bool) -> list[tuple[int, int]]:
    """Places and work around what the accounts would take, and little of both"""
    a = account(query, p, n, before)
    entries, work, first = sums(a, BIG, BIG, early)
    return sorted({(max(room, 0), max(w, 0)) for room in (0, 1, entries // 2, entries - 1, entries, BIG) for w in (0, a.keys - 1, a.keys, first + 2, (a.keys + work) // 2, work - 1, work, BIG)})


@cache
def small() -> list[Request]:
    found: list[Request] = []
    for p, n in [*((p, n) for p in range(3) for n in (0, 1, 2, 4, 9)), (3, 7), (3, 9)]:
        for q in "lcterdnyoz" if p < 3 else "lctny":
            for before in "n01":
                for e in ENGINES:
                    if e in "mk":
                        # What happens to the accounts, for all limits. The pairs too, where records are given up half-way.
                        for room, w in limits(q, p, n, before, e == "m"):
                            plain = {room, w} <= {0, BIG}
                            demands = "tohs1l" if plain else "oh" if room in (1, BIG) or w == BIG else "ot"
                            found += [Request(e, q, p, n, room, w, before, demand, 2 if demand == "s" else 1) for demand in demands]
                    else:
                        found += [Request(e, q, p, n, room, w, before, demand, 2 if demand == "s" else 1)
                                  for room in ((0, 2, BIG) if e == "e" else (0,)) for w in ((0, 9, BIG) if e == "b" else (0,)) for demand in "s1l"]
    return found


def wrong(program: Path, only: str = "") -> list[str]:
    work = {r.text(): expected(r) for r in small() if not only or (r.engine == only and r.before == "n")} | BY_HAND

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


# Each replaces a part of a copy of the sources. The definitions are in files without proofs, so the program can still be built.
FAULTS: Final = (
    ("nothing is changed", "Scoped", "", "", 0),
    ("a released record gives no places back", "Scoped", "next (k + free)", "next free", 1),
    ("a record that is given up for want of a place keeps its places", "Scoped", "next q free w′ refused", "next q 0 w′ refused", 1),
    ("a record that is given up for want of work keeps its places: no matter, since nothing is begun any more", "Scoped", "next q free 0 refused", "next q free′ 0 refused", 0),
    ("the visits of a record that is given up can be spent again", "Scoped", "next q free w′ refused", "next q free w refused", 1),
    ("the visits of a finished record can be spent again", "Scoped", "next q free′ w′ (alive k r)", "next q free′ w (alive k r)", 1),
    ("the visits for the keys can be spent again", "Scoped", "n allowance w [] []", "n allowance budget [] []", 1),
    ("a failure costs nothing", "Making", "own δ fail           = fits p w (priced [] k)", "own δ fail           = fits p (suc w) (priced [] k)", 1),
    ("after a record is given up, the search starts from the caller's decisions", "Scoped", "yield (no-place free (w - w′)) (by-search n own ε a", "yield (no-place free (w - w′)) (by-search n own δ a", 1),
    ("a record is made with the caller's decisions only", "Scoped", "limit 0 [] (rel ++ δ) u", "limit 0 [] δ u", 1),
    ("a scope that isn't over is called so", "Scoped", "within false s limit n free w ((i , false) ∷ own)", "within last s limit n free w ((i , false) ∷ own)", 1))


def fault(name: str, module: str, part: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA29M" / f"{module}.agda"
        text = source.read_text()
        if part and text.count(part) != 1:
            fail(f"the place to change isn't there once: {part}")
        source.write_text(text.replace(part, instead) if part else text)
        found = wrong(build(root), "m")            # the other engines are those of earlier steps
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


def asking(query: str, p: int, n: int, first: int, every: int) -> list[Request]:
    """The first pair, `first` times, and all pairs, `every` times"""
    a = account(query, p, n, "n")
    entries, work, _ = sums(a, BIG, BIG)
    accounts = [(BIG, BIG), *([(entries, work), (entries - 1, BIG), (entries // 2, BIG)] if entries else []), (BIG, work - 1), (BIG, work // 2), (BIG, work // 10), (0, BIG), (BIG, 0)]
    return [R(e, query, p, n, room, w, demand=demand, times=times) for demand, times in (("1", first), ("s", every))
            for e, room, w in [("a", 0, 0), ("s", 0, 0), ("e", BIG, 0), ("b", 0, BIG), *(("m", room, w) for room, w in accounts)]]


PLAN: Final = [
    R("a", "n", 0, 0),                    # hardly more than the start of the program
    *asking("n", 40, 200, 20, 2),         # 40 records in each other, of 16 to 328 entries
    *asking("l", 40, 200, 20, 2),         # one record of 861 entries for all
    *asking("c", 40, 200, 20, 2),         # 41 records of 1 to 41 entries, one after the other
    *asking("t", 60, 200, 4, 4),          # no record is used twice
    *asking("r", 5, 99, 20, 2),           # nor here, and the keys that both trees have come last
    *asking("y", 7, 99, 4, 4),            # one record without an answer, for 128 successes
    *asking("z", 5, 99, 2, 2)]            # 32 of them, each for 32 successes
MEMORY: Final = [r for q, p, n in (("n", 40, 200), ("n", 80, 400), ("l", 40, 200), ("z", 5, 99)) for r in asking(q, p, n, 1, 1) if r.demand == "s"]


def named(r: Request) -> str:
    """The two accounts of a measured request, in words"""
    if r.engine not in "mk":
        return "-"
    entries, work, _ = sums(account(r.query, r.p, r.n, r.before), BIG, BIG)
    part = lambda x, whole: "enough" if x == BIG else "exactly enough" if x == whole and whole else "one too few" if x == whole - 1 else str(x)
    return f"places {part(r.room, entries)}, work {part(r.work, work)}"


def paid() -> None:
    print("request | places and work | most entries at one time | visits | before the first pair | records made | given up for a place | for work | visits thrown away")
    for r in PLAN:
        if r.engine == "m" and r.demand == "s":
            a = account(r.query, r.p, r.n, "n")
            events = told(a.successes, a.keys, r.room, r.work, True)
            of = {name: [c for x, _, c in events if x == name] for name in ("+", "!", "?", "=!")}
            print(" | ".join(map(str, (r.text(), named(r), *sums(a, r.room, r.work), len(of["+"]), len(of["!"]), len(of["?"]), sum(of["!"] + of["?"] + of["=!"])))))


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
    names = {r.text(): named(r) for r in PLAN}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | places and work | elapsed ms, median (range) | allocated MB")
    for request, rows in ((r.text(), groups[r.text()]) for r in PLAN):
        print(f"{request} | {names[request]} | {b.spread([1000 * float(row['elapsed s']) for row in rows])} | {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def memory(program: Path) -> None:
    print("request | entries at one time | resident MiB, default flags | live MB, sampled | collections in that run")
    for r in MEMORY:
        resident, _ = b.peak(program, r.text(), expected(r))
        _, seen = b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        entries = sums(account(r.query, r.p, r.n, r.before), r.room, r.work)[0] if r.engine == "m" else "-"
        print(f"{r.text()} | {entries} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Counting calls in the compiled program

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather", "walk", "select"), "CA22J.Flow": ("walk-on",), "CA28M.Work": ("survey", "gather-within"), "CA27M.Room": ("fill",), "CA29M.Making": ("make",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca29m" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [r for q, p in (("n", 8), ("l", 12), ("c", 12), ("t", 12), ("z", 3)) for r in asking(q, p, 99, 1, 1) if r.demand == "s"]:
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
        case ["paid"]:
            paid()
            return
        case ["fault"]:
            with ThreadPoolExecutor(4) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "memory" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault, paid or table <raw.csv>")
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
                measure(program, int(rounds), Path(raw))


if __name__ == "__main__":
    main()
