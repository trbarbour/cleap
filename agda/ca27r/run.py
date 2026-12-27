#!/usr/bin/env python3
"""Step CA27R: the ordinary or the limited product, chosen from the source term before any record is made. Compiled, checked against
an account that shares no code with the program, and measured (doc/reports/REPORT-CA27R.md). Run by hand; the study's check
covers agda/clients/CA27R and agda/test/refused/CA27R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27r/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27r/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27r/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27r/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27r/run.py fault'                 wrong choices; the check must see them
    python3 agda/ca27r/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the ways of the two fields are listed by CA26M's account.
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
m: Final = landed("ca26m")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27r: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, m, c or C
    query: str         # c, e, a, t, l, u, h or b
    p: int
    n: int
    room: int          # of a record, in entries. The ordinary product doesn't look at it.
    word: str = "y"    # y or w
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # s, 1, l, t, e or w
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.word}{self.before}{self.demand} {self.p} {self.n} {self.room} {self.times}"


NAMES: Final = {**m.NAMES, "b": "barren"}

# ---------------------------------------------------------------------------------------------------------------------
# The account. CA26M's lists the ways of each field from what the source means. They are joined here, without a search. The entries
# are counted from the same lists: the successes that share a record are those with the same way up to their last decision on a
# key of the second field.


@cache
def both(query: str, p: int) -> tuple[m.Ways, m.Ways]:
    return m.both("t" if query == "b" else query, p)         # a number up to 0 is 0, and adds nothing


@dataclass(frozen=True)
class Account:
    status: str
    pairs: tuple[tuple[int, int, int, str], ...]              # the two numbers, the spare fuel, and the bits, the latest first
    records: tuple[int, ...]                                  # for each one its entries, if there is room
    successes: int
    draws: int                                                # the ways through the shared draws that the fuel allows


@cache
def account(query: str, p: int, n: int, before: str) -> Account:
    first, second = both(query, p)
    past = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    theirs = d.reachable(second, past, n)
    pairs: list[tuple[int, int, int, str]] = []
    scopes: dict[object, int] = {}
    draws: set[object] = set()
    successes = 0
    cut = False
    for steps, _ in first:
        shared = tuple(step for step in steps if step[0][0] == "n")
        end = d.joined((shared, 0), past)
        if end is not None and len(end) - len(past) <= n:
            draws.add(shared)
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        own = tuple(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        successes += 1
        last = max((k + 1 for k, (key, _) in enumerate(own) if key in theirs), default=0)
        if own[:last] not in scopes:
            known = past | {key: bit for key, bit in own[:last] if key in theirs}
            sizes = [len(end) - len(known) for other in second if (end := d.joined(other, known)) is not None]
            scopes[own[:last]] = sum(size <= n - last for size in sizes)
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            bits = list(end.values())[len(past):]
            if len(bits) > n:
                cut = True
            else:
                pairs.append((way[1], other[1], n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
    return Account("cut" if cut else "exhausted", tuple(pairs), tuple(scopes.values()), successes, len(draws))


# What the criterion says when the caller gives a plain number, by hand from the source. Without the caller's word it says nothing.
SAYS: Final = {**m.SAYS, "b": "first"}


def is_limited(engine: str, query: str, word: str) -> bool:
    said = SAYS[query] if word == "y" else "unknown"
    return engine == "m" or (engine in "cC" and (said == "first" or (said == "unknown" and engine == "C")))


def expected(r: Request) -> str:
    if r.demand == "w":
        words = [r.word if k % 2 == 0 else {"y": "w", "w": "y"}[r.word] for k in range(r.times)]
        limited = sum(is_limited(r.engine, r.query, word) for word in words)
        return f"{r.times - limited} {limited}\n"
    a = account(r.query, r.p, r.n, r.before)
    how, found = a.status, a.pairs
    match r.demand:
        case "e":
            return f"{sum(min(size, r.room) for size in a.records) if is_limited(r.engine, r.query, r.word) else 0}\n" * r.times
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
    done = subprocess.run(command, cwd=root / "ca27r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca27r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "ccynl 1 3 9 1": "1,1 1,0 0,1 0,0 0,0 exhausted\n", "ccynl 1 3 1 1": "1,1 1,0 0,1 0,0 0,0 exhausted\n", "ccwnl 1 3 9 1": "1,1 1,0 0,1 0,0 0,0 exhausted\n", "mbynl 1 3 9 1": "1,1 1,0 0,0 exhausted\n",
    "ccyne 1 3 9 1": "3\n", "ccyne 1 3 1 1": "2\n", "ccyne 1 3 0 2": "0\n0\n", "ccwne 1 3 9 1": "0\n", "Ccwne 1 3 9 1": "3\n", "fcyne 1 3 9 1": "0\n",
    "cbyne 2 9 9 1": "6\n", "ctyne 2 9 9 1": "0\n", "mtyne 2 9 9 1": "6\n", "cayne 2 9 9 1": "0\n", "Cayne 2 9 9 1": "18\n", "ceyne 2 9 9 1": "6\n", "ccyne 2 9 2 1": "5\n",
    "clyne 1 9 9 1": "3\n", "clynl 1 9 0 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n",
    "ccynw 1 0 0 1": "0 1\n", "ccynw 1 0 0 3": "1 2\n", "ccwnw 1 0 0 3": "2 1\n", "ctynw 1 0 0 1": "1 0\n", "Ctynw 1 0 0 2": "1 1\n", "caynw 1 0 0 1": "1 0\n", "Caynw 1 0 0 1": "0 1\n",
    "cbynw 1 0 0 1": "0 1\n", "cuynw 1 0 0 1": "1 0\n", "chynw 1 0 0 1": "1 0\n", "mtynw 1 0 0 2": "0 2\n", "fcynw 1 0 0 2": "2 0\n",
    "ccyn1 1 3 9 2": "exhausted 2 2 2\n", "ctyns 1 1 9 1": "cut 1 0 0\n", "cbyns 1 1 9 1": "cut 1 0 0\n",
    "xcyns 1 3 9 1": "not a request\n", "cxyns 1 3 9 1": "not a request\n", "ccxns 1 3 9 1": "not a request\n", "ccyxs 1 3 9 1": "not a request\n", "ccynx 1 3 9 1": "not a request\n", "ccyns 1 3 9": "not a request\n"}


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 5, 9)] + [(3, 4), (3, 9)]
    return [Request(e, q, p, n, room, word, before, demand, 2 if demand == "s" else 1) for p, n in sizes for q in NAMES for before in "n01" for e in "fmcC"
            for room in ((0, 1, 2, 99) if e != "f" else (0,)) for word in ("yw" if e in "cC" else "y") for demand in ("s1lte" if word == "y" else "le")] \
        + [Request(e, q, 1, 0, 0, word, demand="w", times=k) for e in "fmcC" for q in NAMES for word in "yw" for k in range(5)]


def wrong(program: Path, largest: int = 3) -> list[str]:
    work = {r.text(): expected(r) for r in small() if r.p <= largest} | BY_HAND

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [x for x in pool.map(differs, work.items()) if x]


def check(program: Path) -> None:
    print("program | what the forecast says | entries stay within the room times the ways through the shared draws, p up to 6")
    for q in NAMES:
        over = [(p, n, room) for p in range(7) for n in range(13) for room in (0, 1, 2, 4, 99)
                if sum(min(size, room) for size in account(q, p, n, "n").records) > room * max(account(q, p, n, "n").draws, 1)]
        if over and SAYS[q] != "unknown":
            fail(f"more entries than the bound allows: {NAMES[q]} {over[0]}")
        print(f"{NAMES[q]} | {SAYS[q]} | {'no, first for p, fuel and room ' + str(over[0]) if over else 'yes'}")
    found = wrong(program)
    if found:
        fail(f"{len(found)} differ, first {found[0]}")
    print(f"compared: {len({r.text() for r in small()} | set(BY_HAND))} requests, {len(BY_HAND)} of them with results written by hand; none differs", flush=True)


# Each replaces a part of a copy of the choice. The proofs would refuse some of them, so the copy has none.
PROOFS: Final = (("module _ (p : Product) (l n : Nat)", "------------------------------------------------------------------------\n-- For a program"),
                 ("  -- Ordered answers and status, and with them", None))
FAULTS: Final = (
    ("nothing is changed but that the proofs are gone", "where-it-pays p unknown      = p", "where-it-pays p unknown      = p", 0),
    ("`unknown` is taken as `shared-first`, whatever the caller wants", "where-it-pays p unknown      = p", "where-it-pays p unknown      = limited", 1),
    ("records are made where nothing comes after the shared draws", "where-it-pays p shared-only  = ordinary", "where-it-pays p shared-only  = limited", 1),
    ("the allowance is taken for the fuel in the stream", "in-turn limited  l n δ t u = in-flow l n δ t u", "in-turn limited  l n δ t u = in-flow l l δ t u", 1),
    ("the caller's decisions are forgotten in the ordinary product", "in-turn ordinary l n δ t u = walk n δ (pair t u) exhausted done", "in-turn ordinary l n δ t u = walk n [] (pair t u) exhausted done", 1),
    ("the entries are counted for the ordinary product too", "entries ordinary l n δ t u = 0", "entries ordinary l n δ t u = Limited-pairs.in-scope-cost l n δ t u", 1))


def fault(name: str, part: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA27R" / "Choice.agda"
        text = source.read_text()
        for start, end in PROOFS:
            if text.count(start) != 1 or (end is not None and text.count(end) != 1):
                fail(f"the proofs aren't there once: {start!r}")
            text = text[:text.index(start)] + (text[text.index(end):] if end else "")
        if text.count(part) != 1:
            fail(f"the part to change isn't there once: {part}")
        source.write_text(text.replace(part, instead))
        found = wrong(build(root), 1)                      # the small numbers are enough to see them
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
BIG: Final = 1000000
MANY: Final = 200000
SIZES: Final = (("c", 40, 40, 4), ("e", 25, 25, 4), ("b", 60, 60, 10), ("l", 40, 860, 4), ("a", 25, 25, 4), ("t", 60, 60, 10))   # query, p, one entry too few for the largest record, times


def asking(q: str, p: int, n: int, few: int, first: int, every: int) -> list[Request]:
    """The first pair, `first` times, and all pairs, `every` times: either product, one that has too little room, and the choice"""
    return [R(e, q, p, n, room, demand=demand, times=times) for demand, times in (("1", first), ("s", every)) for e, room in (("f", 0), ("m", BIG), ("m", few), ("m", 0), ("c", BIG))]


PLAN: Final = [
    *(R("c", q, 1, 0, 0, demand="w", times=k) for q in NAMES for k in (1, MANY)),       # the choice alone
    *(r for q, p, few, k in SIZES for r in asking(q, p, 200, few, 40, k)),
    R("C", "a", 25, 200, BIG, demand="1", times=40), R("C", "a", 25, 200, BIG, times=4),       # `unknown` taken as the limited product
    R("c", "c", 40, 200, BIG, word="w", times=4)]                                      # the caller doesn't say that 40 is a plain number
MEMORY: Final = [R(e, q, p, 200, room) for q, p, few, _ in SIZES for e, room in (("f", 0), ("m", BIG), ("m", few), ("c", BIG))]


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


# ---------------------------------------------------------------------------------------------------------------------
# Counting calls in the compiled program

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA22K.Condition": ("trimmed",), "CA26N.Building": ("build", "entry"), "CA20L.Priced": ("select",), "CA26M.Forecast": ("forecast",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca27r" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [r for q, p, few in (("c", 12, 12), ("e", 12, 12), ("b", 12, 12), ("l", 12, 90), ("a", 12, 12), ("t", 12, 12)) for r in asking(q, p, 99, few, 1, 1)]:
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
