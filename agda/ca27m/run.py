#!/usr/bin/env python3
"""Step CA27M: one limit for all records in scope that are alive together, compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA27M.md). Run by hand; the study's check covers
agda/clients/CA27M and agda/test/refused/CA27M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27m/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27m/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27m/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27m/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27m/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca27m/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the ways of the two trees are listed by CA24N's account.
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


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27m: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, g, n, s, e or k
    query: str         # l, c, t, e, r, d or n
    p: int
    n: int
    room: int          # for all live records, in entries. Only `e` and `k` look at it.
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # s, 1, l, t, h or o
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.room} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. CA24N's lists the ways of each tree and joins them, and doesn't search. What happens to records is read off the list
# of successes: each has a row of scopes, the starts of its way that end with a decision on a key of the second tree. The scopes that the next
# success doesn't have are over.

def levels(p: int) -> list[d.Way]:
    """An answer before each common key, and one after all that lies below it"""
    ways: list[d.Way] = [((), p)]
    for i in reversed(range(p)):
        start = ((("a", i), False), (("b", i), True), (("c", i), False))
        ways = [((start[0], (("b", i), False)), i), *(((*start, *steps), v) for steps, v in ways), ((*start[:2], (("c", i), True)), i), (((("a", i), True),), i)]
    return ways


def chain(p: int) -> list[d.Way]:
    """Eight answers for each number of common keys that are `false` before the first that is `true`"""
    ends = d.digits(3, "end")
    return [((*((("c", i), False) for i in range(j)), *(((("c", j), True),) if j < p else ()), *steps), 8 * j + v) for j in range(p, -1, -1) for steps, v in ends]


@cache
def both(query: str, p: int) -> tuple[list[d.Way], list[d.Way]]:
    return (levels(p), chain(p)) if query == "n" else d.both(query, p)


@dataclass(frozen=True)
class Success:
    own: d.Steps
    scopes: tuple[int, ...]    # where each of its scopes begins in `own`
    sizes: tuple[int, ...]     # the entries of each one's record


@cache
def account(query: str, p: int, n: int, before: str) -> tuple[str, list[d.Pair], list[Success]]:
    first, second = both(query, p)
    past: dict[d.Step, bool] = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    theirs = d.reachable(second, past, n)

    @cache
    def size(noted: d.Steps, left: int) -> int:
        known = past | dict(noted)
        return sum(other[1] is not None and (end := d.joined(other, known)) is not None and len(end) - len(known) <= left for other in second)

    found: list[d.Pair] = []
    successes: list[Success] = []
    cut = False
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        own = tuple(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        scopes = (0, *(k + 1 for k, (key, _) in enumerate(own) if key in theirs))
        successes.append(Success(own, scopes, tuple(size(tuple(step for step in own[:k] if step[0] in theirs), n - k) for k in scopes)))
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            bits = list(end.values())[len(past):]
            if len(bits) > n:
                cut = True
            else:
                found.append((way[1], other[1], n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
    return "cut" if cut else "exhausted", found, successes


@dataclass
class Scope:
    start: d.Steps
    state: int | None = None   # the entries of its record, or None
    lost: bool = False         # its record was given up


def told(successes: list[Success], room: int, early: bool) -> list[tuple[str, int]]:
    """What happens to records, in order"""
    events: list[tuple[str, int]] = []
    free = room
    open_: list[Scope] = []

    def close(scope: Scope) -> None:
        nonlocal free
        if scope.state is not None:
            events.append(("-", scope.state))
            free += scope.state
            scope.state = None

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
        here = open_[-1]
        if here.state is None and not here.lost and not last[-1]:
            if s.sizes[-1] <= free:
                here.state = s.sizes[-1]
                free -= here.state
                events.append(("+", here.state))
            else:
                here.lost = True
                events.append(("!", free))
    while open_:
        close(open_.pop())
    assert free == room
    return events


def highest(events: list[tuple[str, int]]) -> tuple[int, int]:
    """The most entries at one time, and all that are made"""
    live = most = made = 0
    for what, k in events:
        most = max(most, live + (k if what != "-" else 0))
        live += {"+": k, "-": -k, "!": 0}[what]
        made += k if what != "-" else 0
    return most, made


def expected(r: Request) -> str:
    if (r.demand == "t" and r.engine not in "fek") or (r.demand in "ho" and r.engine not in "ek"):
        return "not a request\n"
    how, found, successes = account(r.query, r.p, r.n, r.before)
    match r.demand:
        case "h":
            return "{} {}\n".format(*highest(told(successes, r.room, r.engine == "e"))) * r.times
        case "o":
            return ("".join(f"{what}{k} " for what, k in told(successes, r.room, r.engine == "e")) + "end\n") * r.times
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
    done = subprocess.run(command, cwd=root / "ca27m", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca27m"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    # One record in each other: at 1 the outer one has 16 entries, the inner one 8, and the answer on the right of the common key nobody follows.
    "enno 1 9 99 1": "+16 -16 end\n", "enno 1 9 15 1": "!15 end\n", "enno 1 9 0 1": "!0 end\n", "ennh 1 9 99 1": "16 16\n", "knno 1 9 99 1": "+16 +8 -8 +8 -8 -16 end\n",
    "knno 1 9 23 1": "+16 !7 !7 -16 end\n", "knnh 1 9 23 1": "23 30\n", "knnh 1 9 24 2": "24 32\n24 32\n",
    "enno 2 20 99 1": "+24 +16 -16 -24 end\n", "enno 2 20 40 1": "+24 +16 -16 -24 end\n", "enno 2 20 39 1": "+24 !15 -24 end\n", "enno 2 20 23 1": "!23 +16 -16 end\n", "ennh 2 20 39 1": "39 39\n",
    "enns 0 3 5 1": "exhausted 8 0 28\n", "enno 0 3 5 1": "end\n", "knno 0 3 5 1": "!5 end\n", "eeno 1 3 9 1": "+2 -2 +2 -2 end\n", "ecnl 1 2 0 1": "0,0 cut\n", "gcnl 1 2 0 1": "0,0 cut\n",
    "een1 1 3 0 2": "exhausted 2 0 0\n", "edn1 1 2 1 1": "exhausted 1 1 0\n", "ednt 1 2 1 1": "1,0:0:00 1,1:0:10 0,0:0:01 0,1:0:11 exhausted\n",
    "senh 1 3 9 1": "not a request\n", "gent 1 3 9 1": "not a request\n", "feno 1 3 9 1": "not a request\n", "xens 1 3 9 1": "not a request\n", "exns 1 3 9 1": "not a request\n", "eexs 1 3 9 1": "not a request\n", "eens 1 3 9": "not a request\n"}


ENGINES: Final = "fgnsek"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 4, 5, 6, 9)] + [(3, 5), (3, 7), (3, 9)]
    return [Request(e, q, p, n, room, before, demand, 2 if demand == "s" else 1) for p, n in sizes for q in "lcterdn" for before in "n01" for e in ENGINES
            for room in ((0, 1, 2, 3, 5, 8, 12, 24, 40, 999) if e in "ek" else (0,)) for demand in "s1l" + ("t" if e in "fek" else "") + ("ho" if e in "ek" else "")]


def wrong(program: Path, engines: str = ENGINES) -> list[str]:
    work = {r.text(): expected(r) for r in small() if r.engine in engines} | BY_HAND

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


# Each replaces a part of a copy of the sources. The proofs would refuse all of them, so the copy is without its proofs.
CHANGED: Final = (("Live", "-- 1. Without the notes"), ("Account", "private\n  +-assoc"))
FAULTS: Final = (
    ("nothing is changed, only the proofs are gone", "", "", 0),
    ("a released record gives no places back", "next (k + free)", "next free", 1),
    ("the places of a live record are lent again", "next q left (alive k r)", "next q free (alive k r)", 1),
    ("after a record is given up, the search starts from the caller's decisions", "yield (given-up free) (by-search n own ε a", "yield (given-up free) (by-search n own δ a", 1),
    ("a record that is given up gives no pair", "yield (given-up free) (by-search n own ε a p λ q → next q free refused)", "yield (given-up free) (next p free refused)", 1),
    ("a record is made with the caller's decisions only", "fill with-way free limit 0 [] (rel ++ δ) u", "fill with-way free limit 0 [] δ u", 1),
    ("a scope that isn't over is called so", "within false s limit n free ((i , false) ∷ own)", "within last s limit n free ((i , false) ∷ own)", 1))


def fault(name: str, part: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        for module, end in CHANGED:
            source = root / "clients" / "CA27M" / f"{module}.agda"
            text = source.read_text()
            if text.count(end) != 1:
                fail(f"the end of {module} without its proofs isn't there once")
            source.write_text(text[:text.index(end)])
        source = root / "clients" / "CA27M" / "Live.agda"
        text = source.read_text()
        if part and text.count(part) != 1:
            fail(f"the place to change isn't there once: {part}")
        source.write_text(text.replace(part, instead) if part else text)
        found = wrong(build(root), "e")            # the engines `f` to `s` aren't changed
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


BIG: Final = 1000000


def asking(query: str, p: int, n: int, rooms: tuple[int, ...], first: int, every: int) -> list[Request]:
    """The first pair, `first` times, and all pairs, `every` times"""
    return [R(e, query, p, n, room, demand=demand, times=times) for demand, times, engines in (("1", first, "gn"), ("s", every, "fgns"))
            for e, room in [*((e, 0) for e in engines), *(("e", room) for room in rooms), ("k", BIG)]]


PLAN: Final = [
    *asking("n", 40, 200, (0, 328, 3440, 6879, 6880), 40, 4),  # 40 records in each other, of 16 to 328 entries, each used twice
    *asking("l", 40, 200, (0, 860, 861), 40, 4),               # one record of 861 entries for all
    *asking("c", 40, 200, (0, 20, 41), 40, 4),                 # 41 records of 1 to 41 entries, one after the other
    *asking("t", 60, 200, (0, BIG), 40, 10),                   # no record is used twice
    *asking("e", 5, 99, (0, 31, 32), 40, 4),                   # 32 records of 32 entries, each used 32 times
    *asking("r", 5, 99, (0, BIG), 40, 4)]                      # 1,024 records of 32 entries, each used once
MEMORY: Final = [R(e, q, p, n, room) for q, p, n, rooms in (("n", 40, 200, (0, 328, 1000, 2000, 3440, 6880)), ("n", 80, 400, (0, 6880, 13000, 26560)), ("l", 40, 200, (0, 861)), ("r", 5, 99, (BIG,)))
                 for e, room in [*((e, 0) for e in "fgns"), *(("e", room) for room in rooms), ("k", BIG)]]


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
    print("request | entries at one time | resident MiB, default flags | live MB, sampled | collections in that run")
    for r in MEMORY:
        resident, _ = b.peak(program, r.text(), expected(r))
        _, seen = b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        entries = highest(told(account(r.query, r.p, r.n, r.before)[2], r.room, r.engine == "e"))[0] if r.engine in "ek" else "-"
        print(f"{r.text()} | {entries} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Counting calls in the compiled program

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather", "walk", "select"), "CA22J.Flow": ("walk-on",), "CA27M.Room": ("fill", "put")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca27m" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [*asking("n", 8, 99, (0, 72, 351, 352), 1, 1), *asking("l", 12, 99, (0, 90, 91), 1, 1), *asking("c", 12, 99, (0, 6, 13), 1, 1), *asking("t", 12, 99, (0, BIG), 1, 1), *asking("r", 3, 99, (0, BIG), 1, 1)]:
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
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "memory" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault or table <raw.csv>")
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
