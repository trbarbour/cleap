#!/usr/bin/env python3
"""Step CA20L: the pairs of two independent draws from one record of prices, compared with fresh searches and with CA19L's record,
compiled, checked against an account that shares no code with the program, and measured (doc/reports/REPORT-CA20L.md). Run by
hand; the study's check covers agda/clients/CA20L and agda/test/refused/CA20L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20l/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20l/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20l/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20l/run.py count'                 how often the trees are gone through (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20l/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca20l/run.py table <raw.csv>                                            the summary, from the raw samples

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
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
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
sys.setrecursionlimit(20000)
b: Final = landed("ca13b")
f: Final = b.f


def fail(message: str) -> NoReturn:
    sys.exit(f"ca20l: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, k, p or c
    query: str         # w, n or t
    p: int
    n: int
    before: str = "n"  # n, 1, 2 or 3
    demand: str = "s"  # s, l or t
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. The trees are written from the source `upTo m`, which is m or, on the right, a number up to m - 1. A key is the
# draw and how deep in it the choice is, so the draw that is made for each bound has the same keys.

Key = tuple[str, int]
Past = dict[Key, bool]


@dataclass(frozen=True)
class Answer:
    first: int
    second: int
    spare: int
    bits: str          # the newest first


@dataclass
class Account:
    answers: list[Answer] = field(default_factory=list)
    cut: bool = False

    def draw(self, name: str, m: int, fuel: int, past: Past, bits: str, then: Callable[[int, int, Past, str], None], depth: int = 0) -> None:
        if m == 0:
            then(0, fuel, past, bits)
            return
        key = (name, depth)
        for lower in (False, True) if key not in past else (past[key],):
            if key not in past and fuel == 0:
                self.cut = True
                return
            left, now, seen = (fuel, past, bits) if key in past else (fuel - 1, past | {key: lower}, "01"[lower] + bits)
            if lower:
                self.draw(name, m - 1, left, now, seen, then, depth + 1)
            else:
                then(m, left, now, seen)


BEFORE: Final[dict[str, Past]] = {"n": {}, "1": {("x", 0): False}, "2": {("bound", 0): True}, "3": {("y", 0): True}}


@cache
def account(query: str, p: int, n: int, before: str) -> Account:
    a = Account()

    def second(x: int, fuel: int, past: Past, bits: str) -> None:
        def last(y: int, spare: int, _: Past, all_bits: str) -> None:
            a.answers.append(Answer(x, y, spare, all_bits))
        fuel = n if query == "n" else fuel
        a.draw("x" if query == "t" else "bound", p, fuel, past, bits, lambda m, left, now, seen: a.draw("y", m, left, now, seen, last))
    past = {("x" if query == "t" and name == "bound" else name, depth): bit for (name, depth), bit in BEFORE[before].items()}
    a.draw("x", p, n, past, "", second)
    return a


def expected(r: Request) -> str:
    a = account(r.query, r.p, r.n, r.before)
    how = "cut" if a.cut else "exhausted"
    match r.demand:
        case "s":
            return f"{how} {r.times * len(a.answers)} {r.times * sum(x.first for x in a.answers)} {r.times * sum(x.second for x in a.answers)}\n"
        case "l":
            return ("".join(f"{x.first},{x.second} " for x in a.answers) + how + "\n") * r.times
        case "t":
            return ("".join(f"{x.first},{x.second}:{x.spare}:{x.bits} " for x in a.answers) + how + "\n") * r.times
    fail(f"no demand {r.demand}")


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca20l", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca20l"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run. With p = 1 a number is 1 or 0 at the price 1, and the
# second one is 1, 0 or 0 at the prices 2, 2 and 1.
BY_HAND: Final = {
    "fwnl 1 3 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n", "pwnl 1 3 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n", "pwnl 1 2 1": "1,0 0,0 cut\n", "kwnl 1 2 1": "1,0 0,0 cut\n",
    "pnnl 1 1 1": "1,0 0,0 cut\n", "pwns 1 0 1": "cut 0 0 0\n", "pwns 1 3 2": "exhausted 12 6 4\n", "pw1l 1 2 1": "1,1 1,0 1,0 exhausted\n", "pw2l 1 2 1": "1,0 0,0 exhausted\n",
    "pwnt 1 3 1": "1,1:0:000 1,0:0:100 1,0:1:10 0,1:0:001 0,0:0:101 0,0:1:11 exhausted\n", "ctnl 1 9 1": "1,1 1,0 0,0 exhausted\n",
    "ptnl 1 9 1": "not a request\n", "kwnt 1 9 1": "not a request\n", "xwns 1 9 1": "not a request\n", "pwxs 1 9 1": "not a request\n", "pwns 1 9": "not a request\n"}


def small() -> list[Request]:
    sizes = [(p, n) for p in range(4) for n in range(9)] + [(6, 7), (6, 18), (9, 12)]
    found = []
    for p, n in sizes:
        for before in "n123":
            found += [Request(e, q, p, n, before, d, t) for e, q in ("fw", "kw", "pw", "cw", "fn", "kn", "pn", "ft", "ct") for d, t in (("s", 2), ("l", 1))]
            found += [Request(e, "w", p, n, before, "t") for e in "fp"]
    return found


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


# Each is put in the place of the product that the program calls, so that no proof stands in the way.
FAULTS: Final = (
    ("a failed way or a stopped one isn't in the greatest price", "greatest-of-answers"),
    ("every caller selects with the whole limit", "whole-limit"),
    ("the test for common keys is left out", "no-test"))
CHANGES: Final = {
    "greatest-of-answers": ("engine 'p' 'w' p n = just λ δ → pairs n δ (first-number p) (second-number p)",
                            "engine 'p' 'w' p n = just λ δ → let r = answers-only (gather (λ _ b → b) n 0 [] δ (second-number p)) in walk (λ m own a → select (λ _ b → a , b) m r) n [] δ (first-number p)\n"
                            "  where open import CA20L.Controls using (answers-only)"),
    "whole-limit": ("engine 'p' 'w' p n = just λ δ → pairs n δ (first-number p) (second-number p)",
                    "engine 'p' 'w' p n = just λ δ → whole-limit n δ (first-number p) (second-number p)\n  where open import CA20L.Controls using (whole-limit)"),
    "no-test": ("engine 'c' 't' p n = just λ δ → checked n δ (same-first p) (same-second p)", "engine 'c' 't' p n = just λ δ → pairs n δ (same-first p) (same-second p)")}


def fault(name: str, change: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source, (old, new) = root / "clients" / "CA20L" / "Program.agda", CHANGES[change]
        text = source.read_text()
        if text.count(old) != 1:
            fail(f"the place to change isn't there once: {old}")
        source.write_text(text.replace(old, new))
        found = wrong(build(root))
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
PLAN: Final = [
    *(R(e, "w", 60, n) for n in (120, 180) for e in "fkpc"),               # one search, the schedule of the query as it is
    *(R(e, "n", 60, n) for n in (60, 120) for e in "fkp"),                 # equal limits, CA19L's best case
    *(R(e, "w", 60, n, times=t) for n, t in ((2, 2000), (10, 200), (30, 10)) for e in "fkp"),     # low limits
    *(R(e, "w", 60, 180, "1") for e in "fkp"),                             # one first number is left: one caller only
    *(R(e, "w", 60, 180, x) for x in "23" for e in "fkp"),                 # the second number is decided in part
    *(R(e, "w", p, 3 * p, times=t) for p, t in ((1, 4000), (2, 2000), (4, 800), (8, 200)) for e in "fkp"),   # small bounds
    *(R(e, "t", 60, 180) for e in "fc")]                                   # the triangle, where the test says no
MEMORY: Final = [R(e, "w", p, 3 * p) for p in (30, 60, 90) for e in "fkp"]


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

COUNTED: Final = {"CA20L.Priced": ("walk", "gather", "all-rows", "some-rows"), "Kics.Runtime": ("search",), "CA20L.Product": ("none-known",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca20l" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(name for _, name in places))
    for r in [R(e, "w", p, n) for p, n in ((4, 12), (4, 6), (60, 180), (60, 120)) for e in "fp"] + [R("c", "w", 4, 12), R("p", "w", 4, 12, "1")]:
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
