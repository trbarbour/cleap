#!/usr/bin/env python3
"""Step CA25N: one allowance for the tests of a sequence of pairs, compiled, checked against an account that shares no code with
the program, and measured (doc/reports/REPORT-CA25N.md). Run by hand; the study's check covers agda/clients/CA25N and
agda/test/refused/CA25N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25n/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25n/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25n/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25n/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca25n/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the lists of ways of CA23K's trees are CA23K's.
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
k: Final = landed("ca23k")
b: Final = k.b
f: Final = b.f


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25n: {message}")


@dataclass(frozen=True)
class Pair:
    kind: str                      # w, t, d, l, v or x
    p: int
    n: int                         # the limit of its search

    def text(self) -> str:
        return f"{self.kind}{self.p}:{self.n}"


Budget = tuple[int, int]           # looks and comparisons


@dataclass(frozen=True)
class Request:
    engine: str                    # f, c, b, a, g or r
    pairs: tuple[Pair, ...]
    allowance: Budget = (0, 0)
    most: Budget = (0, 0)          # only the engine g reads it
    times: int = 1
    demand: str = "s"              # s, l, t, i or u

    def text(self) -> str:
        return f"{self.engine}{self.demand} {self.allowance[0]} {self.allowance[1]} {self.most[0]} {self.most[1]} {self.times} {' '.join(p.text() for p in self.pairs)}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. The ways of both trees are listed and joined, as in CA23K's account. What a test finds and takes is worked out
# from the list of all nodes, and not by walking with a budget.

@cache
def both(kind: str, p: int) -> tuple[list, list]:
    if kind != "x":
        first, second = k.both(kind, p)
        return list(first), list(second)
    *others, (steps, right) = k.full_tree(p)
    return k.numbers(3, "x"), [*others, *(((*steps, (("x", 0), bit)), value) for bit, value in ((False, right), (True, 100)))]


@cache
def answers(pair: Pair) -> tuple[str, list[tuple[int, int, str]]]:
    first, second = both(pair.kind, pair.p)
    ways = [(way[1], other[1], "".join(str(int(bit)) for bit in reversed(end.values())))
            for way in first if (after := k.joined(way, {})) is not None for other in second if (end := k.joined(other, after)) is not None]
    return "cut" if any(len(bits) > pair.n for *_, bits in ways) else "exhausted", [w for w in ways if len(w[2]) <= pair.n]


@cache
def needs(kind: str, p: int) -> tuple[int, list[int], bool]:
    """The nodes of the first tree, the comparisons for each node of the second one that is reached, and whether a common key ends it."""
    first, second = (k.nodes(ways) for ways in both(kind, p))
    known = [key for key in reversed(first) if key]
    each = []
    for key in second:
        if key in known:
            return len(first), [*each, known.index(key) + 1], True
        each.append(len(known) if key else 0)
    return len(first), each, False


@cache
def tested(kind: str, p: int, looks: int, compares: int) -> tuple[str, int, int]:
    """The finding, and the looks and comparisons it takes."""
    if compares == 0:
        return "no-compares", 0, 0
    first, each, shared = needs(kind, p)
    if first > looks:
        return "no-looks", looks, 0
    taken = 0
    for place, need in enumerate(each, first + 1):
        if place > looks:
            return "no-looks", looks, taken
        if taken + need > compares:
            return "no-compares", place, compares
        taken += need
    return ("common" if shared else "apart"), first + len(each), taken


def calls(r: Request) -> list[tuple[str, Budget, Budget]]:
    """For each call the finding, what it takes and what is left after it."""
    left, told = r.allowance, []
    for pair in r.pairs * r.times:
        left = r.allowance if r.engine == "b" else (left[0], r.allowance[1]) if r.engine == "r" else left
        given = tuple(map(min, left, r.most)) if r.engine == "g" else left
        name, *taken = tested(pair.kind, pair.p, *given)
        left = (left[0] - taken[0], left[1] - taken[1])
        told.append((name, (taken[0], taken[1]), left))
    return told


def expected(r: Request) -> str:
    if (r.engine in "fc" and r.demand in "iu") or (r.engine == "c" and r.demand == "t"):
        return "not a request\n"
    found = [answers(pair) for pair in r.pairs]
    match r.demand:
        case "i":
            return "".join(f"{name} {left[0]} {left[1]}\n" for name, _, left in calls(r))
        case "u":
            return f"{sum(taken[0] for _, taken, _ in calls(r))} {sum(taken[1] for _, taken, _ in calls(r))}\n"
        case "l":
            return "".join("".join(f"{x},{y} " for x, y, _ in ways) + how + "\n" for how, ways in found) * r.times
        case "t":
            return "".join("".join(f"{x},{y}:{pair.n - len(bits)}:{bits} " for x, y, bits in ways) + how + "\n" for pair, (how, ways) in zip(r.pairs, found)) * r.times
        case _:
            ways = [w for _, more in found for w in more]
            how = "cut" if r.times and any(how == "cut" for how, _ in found) else "exhausted"
            return f"{how} {r.times * len(ways)} {r.times * sum(x for x, *_ in ways)} {r.times * sum(y for _, y, _ in ways)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

R = Request
ENGINES: Final = "fcbagr"


def of(text: str) -> tuple[Pair, ...]:
    return tuple(Pair(word[0], *map(int, word[1:].split(":"))) for word in text.split())


def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca25n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca25n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
GOOD: Final = "2,2 2,1 2,0 1,2 1,1 1,0 0,2 0,1 0,0 exhausted\n"
BAD: Final = "2,2 2,1 2,0 1,2 1,1 1,100 0,2 0,1 0,100 exhausted\n"
BY_HAND: Final = {
    "ai 30 30 0 0 1 d2:9 l2:9 d2:9": "apart 20 26\ncommon 10 20\napart 0 16\n", "au 30 30 0 0 1 d2:9 l2:9 d2:9": "30 14\n",
    "ai 29 30 0 0 1 d2:9 l2:9 d2:9": "apart 19 26\ncommon 9 20\nno-looks 0 16\n", "au 29 30 0 0 1 d2:9 l2:9 d2:9": "29 14\n",
    "ai 100 4 0 0 3 d2:9": "apart 90 0\nno-compares 90 0\nno-compares 90 0\n", "au 100 4 0 0 3 d2:9": "10 4\n",
    "ai 100 12 0 0 1 l2:9 l2:9 d2:9": "common 90 6\ncommon 80 0\nno-compares 80 0\n", "gi 100 12 10 4 1 l2:9 l2:9 d2:9": "no-compares 90 8\nno-compares 80 4\napart 70 0\n",
    "ru 100 6 0 0 3 l2:9": "30 18\n", "bu 10 6 0 0 3 l2:9": "30 18\n", "au 100 6 0 0 3 l2:9": "10 6\n", "ri 100 6 0 0 2 l2:9": "common 90 0\ncommon 80 0\n",
    "gi 15 90 10 4 2 d2:9": "apart 5 86\nno-looks 0 86\n", "gu 50 1000 20 50 4 x12:3": "50 81\n", "ai 9 0 0 0 1 d0:9": "no-compares 9 0\n", "ai 9 1 0 0 1 d0:9": "apart 7 1\n",
    "al 30 30 0 0 1 d2:9 l2:9": GOOD + BAD, "al 100 4 0 0 1 d2:9 l2:9": GOOD + BAD, "gl 0 0 9 9 1 l2:9 d2:9": BAD + GOOD, "at 6 1 0 0 1 d1:3": "1,1:1:00 1,0:1:10 0,1:1:01 0,0:1:11 exhausted\n",
    "as 30 30 0 0 0 d2:9": "exhausted 0 0 0\n", "as 6 1 0 0 2 d1:3 d1:0": "cut 8 4 4\n",
    "fi 1 1 1 1 1 d1:3": "not a request\n", "ct 1 1 1 1 1 d1:3": "not a request\n", "as 1 1 1 1 1 q1:3": "not a request\n", "as 1 1 1 1 1 d1": "not a request\n", "as 1 1 1 1 1": "not a request\n", "zs 1 1 1 1 1 d1:3": "not a request\n"}

SEQUENCES: Final = ("d2:9", "l2:9", "w2:9", "t2:9", "v2:9", "x2:9", "d0:1 d1:2", "d2:9 l2:9 d2:3", "l1:9 l2:4 w1:9", "t1:2 v2:4 x2:4 w2:9", "x3:2 x3:9 v3:9", "w3:9 t3:9 d3:9 l3:4")
ALLOWANCES: Final = ((0, 0), (9, 0), (0, 9), (10, 4), (25, 9), (30, 12), (60, 20), (100, 30), (1000, 12), (45, 1000), (1000, 1000))
MOSTS: Final = ((0, 5), (10, 4), (12, 7), (30, 30), (1000, 1000))


def small() -> list[Request]:
    return [R(e, of(text), allowance, most, times, d) for text in SEQUENCES for times in (1, 3) for e in ENGINES for allowance in (ALLOWANCES if e not in "fc" else ALLOWANCES[:1])
            for most in (MOSTS if e == "g" else MOSTS[:1]) for d in "sltiu"]


def wrong(program: Path) -> list[str]:
    work = {r.text(): expected(r) for r in small()} | BY_HAND

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [d for d in pool.map(differs, work.items()) if d]


def check(program: Path) -> None:
    for text, printed in BY_HAND.items():               # the account must agree with the results by hand too
        head, *words = text.split()
        if printed != "not a request\n":
            numbers = [int(x) for x in words[:5]]
            if expected(R(head[0], of(" ".join(words[5:])), (numbers[0], numbers[1]), (numbers[2], numbers[3]), numbers[4], head[1])) != printed:
                fail(f"the account differs from the result by hand: {text}")
    found = wrong(program)
    if found:
        fail(f"{len(found)} differ, first {found[0]}")
    print(f"compared: {len({r.text() for r in small()} | set(BY_HAND))} requests, {len(BY_HAND)} of them with results written by hand; none differs", flush=True)


# Each replaces one line of the program, so that no proof stands in the way: the module, the line and what is put there.
FAULTS: Final = (
    ("the comparisons are given back before each call", "Program", "way 'a' m = just (one-allowance whole)", "way 'a' m = just (given-back comparisons-again)"),
    ("everything is given back before each call", "Program", "way 'a' m = just (one-allowance whole)", "way 'a' m = just (given-back both-again)"),
    ("the limit for one test is forgotten", "Program", "way 'g' m = just (one-allowance (at-most m))", "way 'g' m = just (one-allowance whole)"),
    ("each search gets one unit of fuel too little", "Program", "just ((t , n) ∷ ts)", "just ((t , n - 1) ∷ ts)"))


def fault(name: str, module: str, line: str, instead: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA25N" / f"{module}.agda"
        text = source.read_text()
        if text.count(line) != 1:
            fail(f"the place to change isn't there once: {line}")
        text = text.replace(line, instead)
        source.write_text(text.replace("open import Asking", "open import Agda.Builtin.Nat using (_-_)\nopen import Asking") if " - " in instead else text)
        found = wrong(build(root))
    if not found:
        fail(f"not noticed: {name}")
    answers_too = sum(1 for x in found if x[2] in "slt")
    return f"{name}: {len(found)} requests differ, {answers_too} of them in the answers, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

AMPLE: Final = (10**7, 10**7)


def price(kind: str, p: int) -> Budget:
    first, each, _ = needs(kind, p)
    return first + len(each), sum(each)


def compared(text: str, times: int, allowance: Budget, most: Budget, engines: str = ENGINES) -> list[Request]:
    return [R(e, of(text), allowance if e in "bagr" else (0, 0), most if e == "g" else (0, 0), times) for e in engines]


DEAR: Final = " ".join(["x12:4"] * 8)
CASES: Final = [
    compared("x12:4", 40, price("x", 12), (1000, 10000)),                          # every test fails late, and the search is short
    compared("l60:121", 40, price("l", 60), (100, 2000)),                          # the same with a search that isn't
    compared("w24:73", 12, (12 * 698 + 1, 12 * 7776 + 1), (1000, 10000)),          # every test succeeds
    compared("w24:73", 12, (AMPLE[0], price("w", 24)[1]), (1000, 10000)),          # the first success takes all comparisons
    compared(f"{DEAR} {' '.join(['w24:73'] * 4)}", 1, (20000, 60000), (1000, 10000)),     # the dear failures come first
    compared(f"{' '.join(['w24:73'] * 4)} {DEAR}", 1, (20000, 60000), (1000, 10000)),     # and last
    compared("w1:4", 4000, AMPLE, (1000, 10000)),                                  # many small calls
    compared("w6:19", 200, AMPLE, (1000, 10000))]
PLAN: Final = [r for case in CASES for r in case]
MEMORY: Final = [R(e, of("w1:4"), allowance, (1000, 10000) if e == "g" else (0, 0), times) for times in (4000, 16000) for e, allowance in (("f", (0, 0)), ("b", AMPLE), ("a", AMPLE), ("a", (0, 10)), ("a", (AMPLE[0], 1)), ("g", AMPLE))]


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

COUNTED: Final = {"CA23K.Inspect": ("collect", "scan", "seek"), "CA25N.Purse": ("collectᵀ",), "Kics.Runtime": ("search", "sameID"), "CA20L.Priced": ("walk", "gather")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca25n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            coded = "".join(c if c.isascii() and c.isalnum() else f"'{ord(c)}'" if ord(c) < 128 else c for c in name)
            tops = {m[1]: place for place, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{coded.replace("ᵀ", ".*")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in PLAN:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=r.text() + "\n", cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(r):
                fail(f"'{r.text()}' differs")
            ticks = {m: [int(x) for x in xs.split(",")] for m, xs in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())}
        print(f"{r.text()} | " + " | ".join(str(ticks[m][place] if m in ticks else 0) for (m, _), place in places.items()))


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
