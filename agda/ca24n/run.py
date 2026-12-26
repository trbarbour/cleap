#!/usr/bin/env python3
"""Step CA24N: one search of the second tree for all successes of the first that have decided its keys alike, compiled, checked
against an account that shares no code with the program, and measured (doc/reports/REPORT-CA24N.md). Run by hand; the study's
check covers agda/clients/CA24N and agda/test/refused/CA24N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24n/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24n/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24n/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24n/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca24n/run.py table <raw.csv>                                            the summary, from the raw samples
    python3 agda/ca24n/run.py hits                                                       by the account alone: how many searches could be shared

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, and how its memory is read is CA13B's.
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
from itertools import product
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


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24n: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, o, b, g, s, w, S, x, X, k or 1
    query: str         # l, c, t, e, r or d
    p: int
    n: int
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # s, l, t or n
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. It lists the ways of each tree and joins them, and doesn't search. A way is the list of its steps, each a key and a
# bit, and what is found at its end. A way joined to an earlier one keeps the steps on new keys, and isn't there if it goes against
# an old one.

Step = tuple[str, int]
Steps = tuple[tuple[Step, bool], ...]
Way = tuple[Steps, int]


def numbers(m: int, key: str) -> list[Way]:
    """The source's `upTo m`: it stops at m, or goes one down and asks again, and at 0 it doesn't ask."""
    return [(tuple(((key, i), True) for i in range(m - v)) + ((((key, m - v), False),) if v else ()), v) for v in range(m, -1, -1)]


def then(ways: list[Way], key: str) -> list[Way]:
    return [((*before, *steps), v) for before, m in ways for steps, v in numbers(m, key)]


def digits(p: int, *keys: str) -> list[Way]:
    """`p` bits of each key, the first one the highest"""
    places = [(key, i) for key in keys for i in range(p)]
    return [(tuple(zip(places, bits)), sum(bit << (len(bits) - 1 - i) for i, bit in enumerate(bits))) for bits in product((False, True), repeat=len(places))]


@cache
def both(query: str, p: int) -> tuple[list[Way], list[Way]]:
    match query:
        case "l":      # pair (upTo p) (upTo (upTo p))
            return numbers(p, "x"), then(numbers(p, "bound"), "y")
        case "c":      # a number is drawn, and both fields draw one up to it
            return then(numbers(p, "n"), "x"), then(numbers(p, "n"), "y")
        case "t":      # x is drawn; pair x (upTo x)
            return numbers(p, "x"), then(numbers(p, "x"), "y")
        case "e":
            return digits(p, "common", "x"), digits(p, "common", "y")
        case "r":
            return digits(p, "x", "common"), digits(p, "common", "y")
        case "d":      # the deepest first
            return [(tuple(((("x", i), i == v)) for i in range(min(v + 1, p))), v) for v in range(p, -1, -1)], digits(p, "y")
    fail(f"no query {query}")


def joined(way: Way, past: dict[Step, bool]) -> dict[Step, bool] | None:
    """The decisions after the way, or None if it isn't there."""
    now = dict(past)
    return now if all(now.setdefault(key, bit) == bit for key, bit in way[0]) else None


def reachable(ways: list[Way], past: dict[Step, bool], n: int) -> set[Step]:
    """The keys that a search from `past` with n units meets, and those of the splits that it can't pay for"""
    met: set[Step] = set()
    for steps, _ in ways:
        now = dict(past)
        for key, bit in steps:
            if len(now) - len(past) > n:
                break
            met.add(key)
            if now.setdefault(key, bit) != bit:
                break
    return met


Pair = tuple[int, int, int, str]
Success = tuple[int, Steps, Steps]     # the fuel it has left, all that it decided, and that part which is on keys of the second tree


@cache
def account(query: str, p: int, n: int, before: str) -> tuple[str, list[Pair], list[Success]]:
    first, second = both(query, p)
    past = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    theirs = reachable(second, past, n)
    found: list[Pair] = []
    successes: list[Success] = []
    cut = False
    for way in first:
        after = joined(way, past)
        if after is None:
            continue
        own = tuple(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        successes.append((n - len(own), own, tuple(step for step in own if step[0] in theirs)))
        for other in second:
            end = joined(other, after)
            if end is None:
                continue
            bits = list(end.values())[len(past):]
            if len(bits) > n:
                cut = True
            else:
                found.append((way[1], other[1], n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
    return "cut" if cut else "exhausted", found, successes


def records(engine: str, successes: list[Success]) -> tuple[int, int]:
    """How many records are made, and how many are there at the end"""
    store: list[tuple[int, Steps]] = []
    made = 0
    for left, own, noted in successes:
        key = own if engine == "X" else noted
        if not any(key == other and (left <= limit if engine in "k1" else left == limit) for limit, other in store):
            made += 1
            store = [(left, key)] if engine == "1" else [(left, key), *store]
    return made, len(store)


STORES: Final = "xXk1"


def expected(r: Request) -> str:
    if (r.demand == "t" and r.engine == "o") or (r.demand == "n" and r.engine not in STORES):
        return "not a request\n"
    how, found, successes = account(r.query, r.p, r.n, r.before)
    match r.demand:
        case "n":
            return f"{records(r.engine, successes)[1]}\n" * r.times
        case "l":
            return ("".join(f"{x},{y} " for x, y, _, _ in found) + how + "\n") * r.times
        case "t":
            return ("".join(f"{x},{y}:{left}:{bits} " for x, y, left, bits in found) + how + "\n") * r.times
        case _:
            return f"{how} {r.times * len(found)} {r.times * sum(x for x, *_ in found)} {r.times * sum(y for _, y, *_ in found)}\n"


def hits() -> None:
    print("query, size, limit | successes of the first tree | records with the same fuel and all decisions | with the same fuel and the shared keys | with enough fuel | with room for one")
    for q, p, n in (("c", 12, 99), ("c", 40, 200), ("t", 60, 200), ("e", 5, 99), ("r", 5, 99), ("d", 8, 99), ("l", 40, 200), ("c", 40, 30)):
        successes = account(q, p, n, "n")[2]
        print(f"{q} {p} {n} | {len(successes)} | " + " | ".join(str(records(e, successes)[0]) for e in "Xxk1"))


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca24n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca24n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "flnl 1 3 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n", "klnl 1 2 1": "1,0 0,0 cut\n", "kcnl 1 3 1": "1,1 1,0 0,1 0,0 0,0 exhausted\n", "scnl 1 2 1": "0,0 cut\n",
    "stnl 1 2 1": "1,1 1,0 0,0 exhausted\n", "xtnn 1 2 1": "2\n", "kcnn 1 3 1": "2\n", "Xcnn 1 3 1": "3\n", "1cnn 1 3 2": "1\n1\n",
    "kenl 1 3 1": "0,0 0,1 1,0 1,1 2,2 2,3 3,2 3,3 exhausted\n", "krnl 1 3 1": "0,0 0,1 1,2 1,3 2,0 2,1 3,2 3,3 exhausted\n", "kenn 1 3 1": "2\n", "Xenn 1 3 1": "4\n", "krnt 1 3 1": "0,0:0:000 0,1:0:100 1,2:0:010 1,3:0:110 2,0:0:001 2,1:0:101 3,2:0:011 3,3:0:111 exhausted\n",
    "kdnl 1 2 1": "1,0 1,1 0,0 0,1 exhausted\n", "kdnl 2 3 1": "0,0 0,1 0,2 0,3 cut\n", "kdnn 2 4 1": "2\n", "ke1l 1 2 1": "2,2 2,3 3,2 3,3 exhausted\n", "kenl 1 1 1": "cut\n", "fenn 1 3 1": "not a request\n", "olnt 1 3 1": "not a request\n", "kxns 1 9 1": "not a request\n", "zlns 1 9 1": "not a request\n",
    "klxs 1 9 1": "not a request\n", "klnx 1 9 1": "not a request\n", "klns 1 9": "not a request\n"}


ENGINES: Final = "fbgswSxXk1"


def engines(query: str) -> str:
    """CA20L's product is right only if nothing is shared."""
    return ENGINES + "o" if query in "ld" else ENGINES


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 4, 5, 6, 9)] + [(3, 5), (3, 7), (3, 9)]
    return [Request(e, q, p, n, before, d, t) for p, n in sizes for q in "lcterd" for before in "n01" for e in engines(q) for d, t in (("s", 2), ("l", 1), ("t", 1), ("n", 1)) if d != "n" or e in STORES]


def wrong(program: Path, only: str = ENGINES + "o") -> list[str]:
    work = {r.text(): expected(r) for r in small() if r.engine in only} | BY_HAND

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


# Each is put in the place of the product that the program calls, so that no proof stands in the way.
CALL: Final = "engine 'k' t u n = just λ δ → Reached-pairs.from-store less-fuel unbounded n δ t u λ o _ → o"
FAULTS: Final = (
    ("the decisions are left out of the key", "Pairs.by-store (λ _ → false) less-fuel unbounded n δ t u λ o _ → o"),
    ("the key is the fuel alone", "Pairs.by-store (λ _ → false) same-fuel unbounded n δ t u λ o _ → o"),
    ("a record serves whatever its fuel was", "Reached-pairs.from-store (λ _ _ → true) unbounded n δ t u λ o _ → o"))


def fault(name: str, ways: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA24N" / "Program.agda"
        text = source.read_text()
        if text.count(CALL) != 1:
            fail(f"the place to change isn't there once: {CALL}")
        source.write_text(text.replace(CALL, f"engine 'k' t u n = just λ δ → {ways}"))
        found = wrong(build(root), "k")        # the other engines aren't changed
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
PLAN: Final = [
    *(R(e, "c", 40, 200) for e in ENGINES),                    # shared, and hardly two successes with the same fuel
    *(R(e, "c", 6, 40, times=100) for e in ENGINES),
    *(R(e, "c", 40, 30, times=5) for e in ENGINES),             # a limit that cuts
    *(R(e, "c", 100, 6) for e in ENGINES),                  # a low limit under large trees
    *(R(e, "e", 5, 99) for e in ENGINES),                      # the same fuel for all, the common keys first
    *(R(e, "r", 5, 99) for e in ENGINES),                      # and last
    *(R(e, "d", 8, 99, times=5) for e in ENGINES + "o"),         # nothing shared, and more fuel each time
    *(R(e, "t", 60, 200, times=5) for e in ENGINES),            # no two successes alike
    *(R(e, "l", 40, 200) for e in ENGINES + "o")]              # nothing shared
MEMORY: Final = [R(e, q, p, n) for q, p, n in (("c", 40, 200), ("r", 5, 99)) for e in ENGINES]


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

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather", "select"), "CA13I.Keys": ("known",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca24n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [R(e, q, p, n) for q, p, n in (("c", 12, 99), ("e", 3, 99), ("r", 3, 99), ("t", 24, 99), ("d", 6, 99), ("l", 12, 99)) for e in engines(q)]:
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
        case ["hits"]:
            hits()
            return
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "memory" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault, hits or table <raw.csv>")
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
