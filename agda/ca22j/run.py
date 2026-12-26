#!/usr/bin/env python3
"""Step CA22J: a third search below every pair of two independent draws, by the priced product and by fresh searches, compiled,
checked against an account that shares no code with the program, and measured (doc/reports/REPORT-CA22J.md). Run by hand; the
study's check covers agda/clients/CA22J and agda/test/refused/CA22J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22j/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22j/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22j/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22j/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22j/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca22j/run.py table <raw.csv>                                            the summary, from the raw samples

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
    sys.exit(f"ca22j: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, r, p, g or q
    query: str         # s or t
    p: int
    n: int
    before: str = "n"  # n, 1, 2 or 3; 3 with the query s only
    demand: str = "s"  # s, l, 1 or 9
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. It lists all ways and filters them, and doesn't search. A draw up to m is m, m - 1, ..., 0. Its way is one step
# down for each number passed, and one step to stop unless it is 0. A step that is decided already costs nothing, and a way
# against a decision isn't there. A way without an answer has a price as well. In the query s
# it ends the pair of two zeros. The third draw of the query t is a coin.

Step = tuple[int, bool]    # how deep, and whether it goes on down
BEFORE: Final[dict[str, tuple[int, Step]]] = {"1": (0, (0, False)), "2": (1, (0, True)), "3": (2, (0, False))}


@cache
def draws(m: int, decided: Step | None) -> list[tuple[int, int]]:
    """The numbers that are left, each with its price, in the order of the search."""
    found = []
    for v in range(m, -1, -1):
        way: list[Step] = [(i, True) for i in range(m - v)] + ([(m - v, False)] if v else [])
        if decided is None or (decided[0], not decided[1]) not in way:
            found.append((v, sum(step != decided for step in way)))
    return found


@cache
def account(query: str, p: int, n: int, before: str) -> tuple[str, list[tuple[int, int]]]:
    which, step = BEFORE.get(before, (-1, (0, False)))
    x, y, z = (step if which == i else None for i in range(3))
    ways: list[tuple[tuple[int, int] | None, int]] = []
    for a, first in draws(p, x):
        for c, second in draws(p, y):
            if query == "t":
                ways += [((a + c, v), first + second + 1) for v in (0, 1)]
            elif a + c == 0:
                ways.append((None, first + second))
            else:
                ways += [((a + c, v), first + second + third) for v, third in draws(a + c - 1, z)]
    return "cut" if any(cost > n for _, cost in ways) else "exhausted", [v for v, cost in ways if v is not None and cost <= n]


def expected(r: Request) -> str:
    how, answers = account(r.query, r.p, r.n, r.before)
    if r.demand == "l":
        return ("".join(f"{s},{v} " for s, v in answers) + how + "\n") * r.times
    if r.demand in "19":
        how, answers = "exhausted", answers[:int(r.demand)]
    return f"{how} {r.times * len(answers)} {r.times * sum(s for s, _ in answers)} {r.times * sum(v for _, v in answers)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca22j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca22j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run. With p = 1 both numbers are 1 or 0 at the price 1.
BY_HAND: Final = {
    "fsnl 1 3 1": "2,1 2,0 1,0 1,0 exhausted\n", "psnl 1 3 1": "2,1 2,0 1,0 1,0 exhausted\n", "psnl 1 2 1": "1,0 1,0 cut\n", "rsnl 1 2 1": "1,0 1,0 cut\n",
    "psns 1 1 1": "cut 0 0 0\n", "psnl 0 0 1": "exhausted\n", "ps1l 1 3 1": "2,1 2,0 1,0 exhausted\n", "ps2l 1 2 1": "1,0 exhausted\n", "ps3l 1 2 1": "2,1 1,0 1,0 exhausted\n",
    "psn1 1 3 2": "exhausted 2 4 2\n", "psn9 1 3 1": "exhausted 4 6 1\n", "psns 1 3 2": "exhausted 8 12 2\n",
    "gsnl 1 2 1": "1,0 1,0 cut\n", "qsnl 1 2 1": "1,0 1,0 cut\n", "qtnl 1 2 1": "cut\n", "ftnl 0 1 1": "0,0 0,1 exhausted\n", "ptnl 1 3 1": "2,0 2,1 1,0 1,1 1,0 1,1 0,0 0,1 exhausted\n",
    "xsns 1 9 1": "not a request\n", "psxs 1 9 1": "not a request\n", "psnx 1 9 1": "not a request\n", "psns 1 9": "not a request\n"}


ENGINES: Final = "frpgq"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(4) for n in range(13)] + [(6, 7), (6, 24), (8, 14)]
    return [Request(e, q, p, n, before, d, t) for p, n in sizes for q, some in (("s", "n123"), ("t", "n12")) for before in some for e in ENGINES
            for d, t in (("s", 2), ("l", 1), ("1", 1), ("9", 2))]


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
CALL: Final = "engine 'p' 's' p n = just (pieces-s product) where open Draws p n"
FAULTS: Final = (
    ("every third search starts with the limit of the whole search", "whole-limit all-of"),
    ("the third search isn't told what the first number decided", "what-is-left no-first"),
    ("the third search isn't told what the second number decided", "what-is-left no-second"),
    ("the third search isn't told what the caller decided", "what-is-left no-caller"))


def fault(name: str, ways: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA22J" / "Program.agda"
        text = source.read_text()
        if text.count(CALL) != 1:
            fail(f"the place to change isn't there once: {CALL}")
        source.write_text(text.replace(CALL, f"engine 'p' 's' p n = just λ δ → at-once (threading {ways} (searching (third p)) n δ (first-tree p) (second-tree p))\n"
                                             "  where open import CA22J.Controls using (threading ; whole-limit ; what-is-left ; all-of ; no-first ; no-second ; no-caller)"))
        found = wrong(build(root))
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
PLAN: Final = [
    *(R(e, "s", p, 4 * p, times=t) for p, t in ((2, 800), (6, 40), (12, 6), (24, 1)) for e in ENGINES),      # everything
    *(R(e, "t", p, 2 * p + 1, times=t) for p, t in ((2, 2000), (6, 400), (24, 20), (60, 2)) for e in ENGINES),
    *(R(e, "s", 24, n, times=t) for n, t in ((6, 400), (12, 100)) for e in ENGINES),                         # low limits: many pairs end early
    *(R(e, "t", 60, n, times=t) for n, t in ((6, 400), (30, 20)) for e in ENGINES),
    *(R(e, "t", 60, 121, x) for x in "12" for e in ENGINES),                                                 # decisions of the caller
    *(R(e, q, p, n, "n", d, 20 if e in "frp" else 4000) for q, p, n in (("s", 12, 48), ("t", 60, 121)) for d in "19" for e in ENGINES)]   # early demand
MEMORY: Final = [R(e, q, p, n) for q, p, n in (("s", 24, 96), ("t", 60, 121)) for e in ENGINES]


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

COUNTED: Final = {"CA20L.Priced": ("walk", "gather"), "CA22J.Continue": ("offers", "priciest", "serve"), "CA22J.Flow": ("walk-on", "serve-on"), "CA13A.Stream": ("walk",), "Kics.Runtime": ("search", "sameID")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca22j" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [R(e, q, p, n, "n", d) for q, p, n, d in (("s", 2, 8, "s"), ("s", 24, 96, "s"), ("s", 24, 12, "s"), ("s", 24, 96, "1"), ("t", 60, 121, "s"), ("t", 60, 121, "1"), ("t", 60, 121, "9")) for e in ENGINES]:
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
