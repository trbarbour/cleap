#!/usr/bin/env python3
"""Step CA23K: a test with a budget of its own that decides whether two trees are searched apart, compiled, checked
against an account that shares no code with the program, and measured (doc/reports/REPORT-CA23K.md). Run by hand; the study's
check covers agda/clients/CA23K and agda/test/refused/CA23K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23k/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23k/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23k/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23k/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23k/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca23k/run.py table <raw.csv>                                            the summary, from the raw samples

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
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from itertools import islice, product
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
    sys.exit(f"ca23k: {message}")


@dataclass(frozen=True)
class Request:
    engine: str                    # f, c, b or s
    query: str                     # w, t, d, l or v
    p: int
    n: int
    looks: int = 0                 # the budgets of the test. Only the engine b reads them.
    compares: int = 0
    last: int = 1                  # how often, or how many pairs for the demand 1
    before: str = "n"              # n, 1 or 2
    demand: str = "s"              # s, l, t, 1 or i

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.looks} {self.compares} {self.last}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. It lists the ways of each tree and joins them, and doesn't search. A way is the list of its steps, each a key and a
# bit, and what is found at its end. A way joined to an earlier one keeps the steps on new keys, and isn't there if it goes
# against an old one. What the test finds is worked out from the list of all nodes, and not by walking with a budget.

Key = tuple[str, int]
Way = tuple[tuple[tuple[Key, bool], ...], int]


def numbers(m: int, key: str) -> list[Way]:
    """The source's `upTo m`, and a line of m splits: it stops at m, or goes one down and asks again, and at 0 it doesn't ask."""
    return [(tuple(((key, i), True) for i in range(m - v)) + ((((key, m - v), False),) if v else ()), v) for v in range(m, -1, -1)]


def full_tree(depth: int) -> Iterator[Way]:
    for bits in product((False, True), repeat=depth):
        yield tuple((("v" + "".join(str(int(b)) for b in bits[:i]), i), bit) for i, bit in enumerate(bits)), sum(bits)


def leftmost(depth: int) -> Iterator[Way]:
    """The first ways of a full tree that nobody could list: only the last eight splits are varied."""
    for way, right in full_tree(8):
        start = tuple((("v" + "0" * i, i), False) for i in range(depth - 8))
        yield start + tuple(((f"v{'0' * (depth - 8)}{key[1:]}", depth - 8 + i), bit) for (key, i), bit in way), right


def both(query: str, p: int) -> tuple[Iterable[Way], Iterable[Way]]:
    match query:
        case "w" | "t":                         # the second number draws its bound, and then a number up to that
            bound = "b" if query == "w" else "x"
            return numbers(p, "x"), [((*steps, *more), y) for steps, m in numbers(p, bound) for more, y in numbers(m, "y")]
        case "d":
            return numbers(p, "x"), numbers(p, "y")
        case "l":
            *others, (steps, _) = numbers(p, "y")
            return numbers(p, "x"), [*others, *(((*steps, (("x", 0), bit)), value) for bit, value in ((False, 0), (True, 100)))]
        case _:
            return numbers(3, "x"), leftmost(p) if p > 16 else list(full_tree(p))


def joined(way: Way, past: dict[Key, bool]) -> dict[Key, bool] | None:
    """The decisions after the way, or None if it isn't there."""
    now = dict(past)
    return now if all(now.setdefault(key, bit) == bit for key, bit in way[0]) else None


def pairs(query: str, p: int, before: str) -> Iterator[tuple[int, int, str]]:
    first, second = both(query, p)
    steps = next(iter(first if before == "1" else second))[0] if before != "n" else ()
    past = {steps[0][0]: True} if steps else {}
    for way in first:
        if (after := joined(way, past)) is not None:
            for other in second if isinstance(second, list) else both(query, p)[1]:
                if (end := joined(other, after)) is not None:
                    yield way[1], other[1], "".join(str(int(bit)) for bit in reversed(list(end.values())[len(past):]))


@cache
def account(query: str, p: int, n: int, before: str) -> tuple[str, list[tuple[int, int, str]]]:
    ways = list(pairs(query, p, before))
    return "cut" if any(len(bits) > n for _, _, bits in ways) else "exhausted", [w for w in ways if len(w[2]) <= n]


def nodes(ways: list[Way], depth: int = 0) -> list[Key | None]:
    """The keys of the splits, and None for an end, in the order in which a tree is read: itself, its left side, its right side."""
    if len(ways) == 1 and len(ways[0][0]) == depth:
        return [None]
    keys = {way[0][depth][0] for way in ways}
    assert len(keys) == 1, "the ways are no tree"
    return [*keys, *(x for bit in (False, True) for x in nodes([w for w in ways if w[0][depth][1] == bit], depth + 1))]


@cache
def reading(query: str, p: int) -> tuple[list[Key | None], list[Key | None]]:
    first, second = both(query, p)
    return nodes(list(first)), nodes(list(second))


def finding(query: str, p: int, looks: int, compares: int) -> str:
    first, second = reading(query, p)
    if len(first) > looks:
        return f"no-looks {compares}"
    known = [key for key in reversed(first) if key]
    for place, key in enumerate(second, len(first) + 1):
        if place > looks:
            return f"no-looks {compares}"
        need = known.index(key) + 1 if key in known else len(known) if key else 0
        if need > compares:
            return f"no-compares {looks - place}"
        compares -= need
        if key in known:
            return f"common {looks - place} {compares}"
    return f"apart {looks - len(first) - len(second)} {compares}"


def expected(r: Request) -> str:
    if (r.engine == "s" and r.query != "w") or (r.engine == "c" and r.demand == "t") or (r.engine != "b" and r.demand == "i"):
        return "not a request\n"
    if r.demand == "i":
        return finding(r.query, r.p, r.looks, r.compares) + "\n"
    if r.demand == "1":
        found = list(islice(((x, y) for x, y, bits in pairs(r.query, r.p, r.before) if len(bits) <= r.n), r.last))
        return "".join(f"{x},{y} " for x, y in found) + ("more" if len(found) == r.last else account(r.query, r.p, r.n, r.before)[0]) + "\n"
    how, ways = account(r.query, r.p, r.n, r.before)
    match r.demand:
        case "l":
            return ("".join(f"{x},{y} " for x, y, _ in ways) + how + "\n") * r.last
        case "t":
            return ("".join(f"{x},{y}:{r.n - len(bits)}:{bits} " for x, y, bits in ways) + how + "\n") * r.last
        case _:
            return f"{how} {r.last * len(ways)} {r.last * sum(x for x, *_ in ways)} {r.last * sum(y for _, y, _ in ways)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

R = Request

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca23k", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca23k"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "bdni 2 0 10 4 1": "apart 0 0\n", "bdni 2 0 9 4 1": "no-looks 0\n", "bdni 2 0 10 3 1": "no-compares 2\n", "bdni 2 0 4 9 1": "no-looks 9\n", "bdni 0 0 0 7 1": "no-looks 7\n", "bdni 0 0 2 0 1": "apart 0 0\n",
    "blni 2 0 100 100 1": "common 90 94\n", "blni 2 0 9 100 1": "no-looks 96\n", "bvni 200 0 50 1000 1": "no-looks 871\n", "btni 1 0 9 9 1": "common 5 8\n",
    "bdnl 1 1 9 9 1": "cut\n", "bdnl 1 2 9 9 1": "1,1 1,0 0,1 0,0 exhausted\n", "bdnl 2 2 0 0 1": "2,2 cut\n", "bdnt 1 3 6 1 1": "1,1:1:00 1,0:1:10 0,1:1:01 0,0:1:11 exhausted\n",
    "bln1 2 9 0 0 6": "2,2 2,1 2,0 1,2 1,1 1,100 more\n", "bvn1 200 300 50 1000 2": "3,0 3,1 more\n", "sdns 1 9 9 9 1": "not a request\n", "fdni 1 9 9 9 1": "not a request\n", "cdnt 1 9 9 9 1": "not a request\n",
    "bxns 1 9 9 9 1": "not a request\n", "bdxs 1 9 9 9 1": "not a request\n", "bdns 1 9 9 9": "not a request\n"}


ENGINES: Final = "fcbs"
BUDGETS: Final = ((0, 0), (5, 3), (9, 100), (20, 4), (1000, 6), (1000, 1000))


def small() -> list[Request]:
    routes = [(e, budget) for e in ENGINES for budget in (BUDGETS if e == "b" else BUDGETS[:1])]
    runs = [R(e, q, p, n, *budget, last, before, d) for p in range(4) for n in (0, 1, 2, 4, 9) for q in "wtdlv" for before in "n12" for e, budget in routes
            for d, last in (("s", 2), ("l", 1), ("t", 1), ("1", 3))]
    return runs + [R("b", q, p, 0, looks, compares, demand="i") for q in "wtdlv" for p in range(4) for looks in (*range(27), 60) for compares in (0, 1, 3, 4, 6, 9, 99)]


def wrong(program: Path) -> list[str]:
    work = {r.text(): expected(r) for r in small()} | BY_HAND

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


# Each is put in the place of the client that the program calls, so that no proof stands in the way.
CALL: Final = "pairs-by (request 'b' q p n b c)   t u = just λ δ → Pairs.bounded b c n δ t u"
FAULTS: Final = (
    ("looks that ran out are taken for `apart`", "Pairs.by-finding (no-more-looks (inspect b c t u)) n δ t u"),
    ("comparisons that ran out are taken for `apart`", "Pairs.by-finding (no-more-compares (inspect b c t u)) n δ t u"),
    ("the product whatever the test says", "Pairs.by-finding true n δ t u"),
    ("the search after the test gets the looks as its fuel", "instead (is-apart (inspect b c t u)) δ"))
HELPERS: Final = """
  where
  no-more-looks no-more-compares : Finding → Bool
  no-more-looks (no-looks _) = true
  no-more-looks v            = is-apart v
  no-more-compares (no-compares _) = true
  no-more-compares v               = is-apart v
  instead : Bool → Decisions → Pairs-of
  instead true  δ = Pairs.by-finding true n δ t u
  instead false δ = search b δ (pair t u)"""


def fault(name: str, ways: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA23K" / "Program.agda"
        text = source.read_text()
        if text.count(CALL) != 1:
            fail(f"the place to change isn't there once: {CALL}")
        source.write_text(text.replace(CALL, f"pairs-by (request 'b' q p n b c)   t u = just λ δ → {ways}{HELPERS}"))
        found = wrong(build(root))
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

AMPLE: Final = (10**7, 10**7)
SMALL: Final = (100, 1000)


def exact(q: str, p: int) -> tuple[int, int]:
    """The budgets that are just enough to read both trees."""
    first, second = reading(q, p)
    return len(first) + len(second), sum(1 for x in first if x) * sum(1 for x in second if x)


def routes(q: str, p: int, n: int, last: int = 1, demand: str = "s", engines: str = ENGINES) -> list[Request]:
    looks, compares = exact(q, p)
    tests = [AMPLE, (looks - 1, compares), (looks, compares // 2), SMALL] if p >= 24 else [AMPLE, (looks - 1, compares)]
    return [R(e, q, p, n, *budget, last, demand=demand) for e in engines for budget in (tests if e == "b" else [(0, 0)])]


PLAN: Final = [
    *(r for p, last in ((1, 4000), (6, 200), (24, 6), (60, 1)) for r in routes("w", p, 3 * p + 1, last)),       # nothing is shared
    *(r for p, last in ((6, 200), (60, 1)) for r in routes("d", p, 2 * p, last, engines="fcb")),                # two deep lines
    *(r for p, last in ((6, 200), (60, 1)) for r in routes("l", p, 2 * p + 1, last, engines="fcb")),            # the common key comes last
    *(R(e, "v", p, 300, *budget, 1, demand="1") for p in (8, 12, 16, 20) for e, budget in (("f", (0, 0)), ("c", (0, 0)), ("b", AMPLE), ("b", SMALL))),    # one pair, and a wide tree
    *(R(e, "v", 200, 300, *SMALL, 1, demand="1") for e in "fb"),
    *(R(e, "v", 14, 4, *budget) for e, budget in (("f", (0, 0)), ("c", (0, 0)), ("b", AMPLE), ("b", SMALL)))]    # little fuel
MEMORY: Final = [*routes("w", 60, 181), R("c", "v", 16, 300, demand="1"), R("b", "v", 16, 300, *SMALL, demand="1")]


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

COUNTED: Final = {"CA23K.Inspect": ("collect", "scan", "seek"), "CA13I.Keys": ("keys", "known"), "Kics.Runtime": ("search", "sameID"), "CA13A.Stream": ("walk",), "CA20L.Priced": ("walk", "gather")}
COUNT: Final = [*routes("w", 24, 73), *routes("d", 60, 120, engines="fcb"), *routes("l", 60, 121, engines="fcb"), *(R(e, "v", 12, 300, *budget, demand="1") for e, budget in (("f", (0, 0)), ("c", (0, 0)), ("b", AMPLE), ("b", SMALL))),
                *(R(e, "v", 200, 300, *SMALL, demand="1") for e in "fb")]


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca23k" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in COUNT:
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
