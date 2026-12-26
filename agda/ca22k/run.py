#!/usr/bin/env python3
"""Step CA22K: a product of two trees that may have a key in common, with three tests for when it is right, compiled, checked
against an account that shares no code with the program, and measured (doc/reports/REPORT-CA22K.md). Run by hand; the study's
check covers agda/clients/CA22K and agda/test/refused/CA22K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22k/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22k/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22k/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22k/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22k/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca22k/run.py table <raw.csv>                                            the summary, from the raw samples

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
    sys.exit(f"ca22k: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, o, b or g
    query: str         # w, s or c
    p: int
    n: int
    before: str = "n"  # n, 0, 1, u or v
    demand: str = "s"  # s, l or t
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. It lists the ways of each tree and joins them, and doesn't search. A way is the list of its steps, each a key and a
# bit, and what is found at its end. `S` is the shared key. The second number of `loose p` draws its
# bound (`b`), and then a number up to that (`y`). A way joined to an earlier one keeps the steps on new keys, and isn't there if
# it goes against an old one.

Step = tuple[str, int]
Way = tuple[tuple[tuple[Step, bool], ...], int | None]


def numbers(m: int, key: str) -> list[Way]:
    """The source's `upTo m`: it stops at m, or goes one down and asks again, and at 0 it doesn't ask."""
    return [(tuple(((key, i), True) for i in range(m - v)) + ((((key, m - v), False),) if v else ()), v) for v in range(m, -1, -1)]


def second_numbers(p: int) -> list[Way]:
    return [((*bound, *steps), y) for bound, m in numbers(p, "b") for steps, y in numbers(m or 0, "y")]


def under(key: Step, bit: bool, ways: list[Way]) -> list[Way]:
    return [(((key, bit), *steps), found) for steps, found in ways]


SHARED: Final[Step] = ("S", 0)
OWN: Final[Step] = ("J", 0)


@cache
def both(query: str, p: int) -> tuple[list[Way], list[Way]]:
    first, second = numbers(p, "x"), second_numbers(p)
    if query == "w":
        return first, second
    second = under(SHARED, False, second) + [(((SHARED, True),), 200)]
    if query == "s":
        return under(SHARED, False, first) + [(((SHARED, True),), 100)], second
    return under(OWN, False, first) + under(OWN, True, under(SHARED, False, [((), None)]) + under(SHARED, True, [((), None)])), second


def joined(way: Way, past: dict[Step, bool]) -> dict[Step, bool] | None:
    """The decisions after the way, or None if it isn't there."""
    now = dict(past)
    return now if all(now.setdefault(key, bit) == bit for key, bit in way[0]) else None


@cache
def account(query: str, p: int, n: int, before: str) -> tuple[str, list[tuple[int, int, int, str]]]:
    past = {"0": {SHARED: False}, "v": {SHARED: False}, "1": {SHARED: True}}.get(before, {})
    first, second = both(query, p)
    found, dearest = [], 0
    for way in first:
        after = joined(way, past)
        if after is None:
            continue
        ends = [(after, None)] if way[1] is None else [(end, other[1]) for other in second if (end := joined(other, after)) is not None]
        for end, value in ends:
            bits = list(end.values())[len(past):]
            dearest = max(dearest, len(bits))
            if value is not None and way[1] is not None and len(bits) <= n:
                found.append((way[1], value, n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
    return "cut" if dearest > n else "exhausted", found


def expected(r: Request) -> str:
    if r.demand == "t" and r.engine == "o":
        return "not a request\n"
    how, found = account(r.query, r.p, r.n, r.before)
    match r.demand:
        case "l":
            return ("".join(f"{x},{y} " for x, y, _, _ in found) + how + "\n") * r.times
        case "t":
            return ("".join(f"{x},{y}:{left}:{bits} " for x, y, left, bits in found) + how + "\n") * r.times
        case _:
            return f"{how} {r.times * len(found)} {r.times * sum(x for x, *_ in found)} {r.times * sum(y for _, y, *_ in found)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca22k", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca22k"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "fwnl 1 3 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n", "gwnl 1 2 1": "1,0 0,0 cut\n", "bs1l 5 0 1": "100,200 exhausted\n", "gs1l 5 0 2": "100,200 exhausted\n100,200 exhausted\n",
    "bsnl 0 1 1": "0,0 100,200 exhausted\n", "gsnl 0 1 1": "0,0 100,200 exhausted\n", "gsnl 0 0 1": "cut\n", "gsnt 0 3 1": "0,0:2:0 100,200:2:1 exhausted\n", "bs0l 1 2 1": "1,0 0,0 cut\n",
    "gcnl 0 2 1": "0,0 0,200 exhausted\n", "gcnl 0 1 1": "cut\n", "gc0l 0 1 1": "0,0 exhausted\n", "gc1s 0 1 3": "exhausted 3 0 600\n", "gcnt 0 2 1": "0,0:0:00 0,200:0:10 exhausted\n",
    "xsns 1 9 1": "not a request\n", "gxns 1 9 1": "not a request\n", "gsxs 1 9 1": "not a request\n", "gsnx 1 9 1": "not a request\n", "osnt 1 9 1": "not a request\n", "gsns 1 9": "not a request\n"}


ENGINES: Final = "fobg"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(4) for n in range(12)] + [(6, 7), (6, 24), (8, 14)]
    return [Request(e, q, p, n, before, d, t) for p, n in sizes for q in "wsc" for before in "n01uv" for e in ENGINES for d, t in (("s", 2), ("l", 1), ("t", 1))]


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
CALL: Final = "engine 'g' t u n = just λ δ → guarded-pairs n δ t u"
FAULTS: Final = (
    ("the product without a test", "pairs n δ t u"),
    ("the record is made without the caller's decisions", "pairs-of (gather (λ _ y → y) n 0 [] [] u) n δ t"),
    ("every first answer selects by the limit of the whole search", "whole-of (gather (λ _ y → y) n 0 [] δ u) n δ t"),
    ("any decision of the caller is taken for one on the shared key", "by-any δ n t u"))
HELPERS: Final = """
  where
  open import CA20L.Priced using (walk ; gather ; select ; Priced)
  open import CA20L.Product using (pairs)
  pairs-of whole-of : Priced Nat → Nat → Decisions → Tree Nat → Pairs
  pairs-of r n δ t = walk (λ m own x → select (λ _ y → x , y) m r) n [] δ t
  whole-of r n δ t = walk (λ m own x → select (λ _ y → x , y) n r) n [] δ t
  by-any : Decisions → Nat → Tree Nat → Tree Nat → Pairs
  by-any (d ∷ []) n t u = search n (d ∷ []) (pair t u)
  by-any δ        n t u = pairs n δ t u"""


def fault(name: str, ways: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA22K" / "Program.agda"
        text = source.read_text()
        if text.count(CALL) != 1:
            fail(f"the place to change isn't there once: {CALL}")
        source.write_text(text.replace(CALL, f"engine 'g' t u n = just λ δ → {ways}{HELPERS}"))
        found = wrong(build(root))
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
SIZES: Final = ((1, 4000), (6, 200), (24, 6), (60, 1))
PLAN: Final = [
    *(R(e, "s", p, 2 * p + 1 + p, "0", times=t) for p, t in SIZES for e in ENGINES),          # the shared key is preset
    *(R(e, "s", p, 3 * p + 2, times=t) for p, t in SIZES for e in ENGINES),                   # it is open
    *(R(e, "c", p, 3 * p + 3, times=t) for p, t in SIZES for e in ENGINES),                   # only a failing way has it
    *(R(e, "s", 60, 181, "v") for e in ENGINES),                                     # forty decisions that don't matter
    *(R(e, "w", p, 3 * p + 1, times=t) for p, t in SIZES for e in ENGINES),                   # nothing is shared
    *(R(e, "s", 60, 6, "0", times=100) for e in ENGINES)]                                     # a low limit
MEMORY: Final = [R(e, q, 60, 183, before) for q, before in (("s", "0"), ("s", "n"), ("c", "n")) for e in ENGINES]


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

COUNTED: Final = {"Kics.Runtime": ("search", "decided", "sameID"), "CA20L.Priced": ("walk", "gather"), "CA13I.Keys": ("known", "insert"), "CA22K.Condition": ("trimmed",), "CA22K.Tests": ("none-open", "clear")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca22k" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [R(e, q, 24, 75, before) for q, before in (("s", "0"), ("s", "v"), ("s", "n"), ("c", "n"), ("w", "n"), ("w", "u")) for e in ENGINES] + [R(e, "s", 60, 6, "0") for e in ENGINES]:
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
