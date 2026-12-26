#!/usr/bin/env python3
"""Step CA22N: a check on the source decides between CA20L's product and the ordinary search, compiled, checked against an account
that shares no code with the program, and measured (doc/reports/REPORT-CA22N.md). Run by hand; the study's check covers
agda/clients/CA22N and agda/test/refused/CA22N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22n/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22n/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22n/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22n/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca22n/run.py table <raw.csv>                                            the summary, from the raw samples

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
    sys.exit(f"ca22n: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, s, c, x, a or v
    query: str         # l, b, c, t, o or u
    p: int
    n: int
    before: str = "n"  # n or 1
    demand: str = "s"  # s, l or t
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. It lists the ways of each field from the declarations in the source and joins them, and doesn't search. A way is the
# list of its steps, each a key and a bit, and the number at its end. A key is the draw and how deep in it the choice is. A way
# joined to an earlier one keeps the steps on new keys, and isn't there if it goes against an old one.

Step = tuple[str, int]
Way = tuple[tuple[tuple[Step, bool], ...], int]


def draw(m: int, key: str) -> list[Way]:
    """The source's `upTo m`: it stops at m, or goes one down and asks again, and at 0 it doesn't ask."""
    return [(tuple(((key, i), True) for i in range(m - v)) + ((((key, m - v), False),) if v else ()), v) for v in range(m, -1, -1)]


def then(ways: list[Way], key: str, factor: int = 1) -> list[Way]:
    """`upTo` of a number that is drawn first, `factor` times"""
    return [((*before, *steps), v) for before, m in ways for steps, v in draw(factor * m, key)]


@cache
def fields(query: str, p: int) -> tuple[list[Way], list[Way]]:
    match query:
        case "l":      # pair (upTo p) (upTo (upTo p))
            return draw(p, "x"), then(draw(p, "bound"), "y")
        case "b":      # pair (upTo p) (upTo p), two draws
            return draw(p, "x"), draw(p, "y")
        case "c":      # the same with the argument `upTo p`, drawn once
            return then(draw(p, "n"), "x"), then(draw(p, "n"), "y")
        case "t":      # x is drawn; pair x (upTo x)
            return draw(p, "x"), then(draw(p, "x"), "y")
        case "o" | "u":  # x is drawn up to n; pair (x + x) (upTo (double (upTo m))), where n and m are drawn, in `u` as one
            twice = [(steps, 2 * v) for steps, v in then(draw(p, "n"), "x")]
            return twice, then(then(draw(p, "m" if query == "o" else "n"), "z"), "y", 2)
    fail(f"no query {query}")


def joined(way: Way, past: dict[Step, bool]) -> dict[Step, bool] | None:
    """The decisions after the way, or None if it isn't there."""
    now = dict(past)
    return now if all(now.setdefault(key, bit) == bit for key, bit in way[0]) else None


Pair = tuple[int, int, int, str]


@cache
def account(query: str, p: int, n: int, before: str, limits: str) -> tuple[str, list[Pair]]:
    """`limits` is `left`: a second number has what the first one left. `whole`: it has all of n again. `once`: the same, and
    what the first number decided is forgotten."""
    first, second = fields(query, p)
    past = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: True}
    found: list[Pair] = []
    cut = False
    for way in first:
        after = joined(way, past)
        if after is None:
            continue
        paid = len(after) - len(past)
        if limits != "left" and paid > n:
            cut = True
            continue
        start, fuel = (past, n) if limits == "once" else (after, n if limits == "whole" else n - paid)
        for other in second:
            end = joined(other, start)
            if end is None:
                continue
            left = fuel - (len(end) - len(start))
            cut |= left < 0
            if left >= 0:
                found.append((way[1], other[1], left, "".join(str(int(bit)) for bit in reversed(list(end.values())[len(past):]))))
    return "cut" if cut else "exhausted", found


YES: Final = "lbo"      # the queries whose fields share no draw


def expected(r: Request) -> str:
    if r.engine == "v":
        return f"{r.times if r.query in YES else r.times // 2}\n"
    if r.demand == "t" and r.engine not in "fs":
        return "not a request\n"
    how, found = account(r.query, r.p, r.n, r.before, {"x": "once", "a": "whole"}.get(r.engine, "left"))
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
    done = subprocess.run(command, cwd=root / "ca22n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca22n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "flnl 1 3 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n", "slnl 1 2 1": "1,0 0,0 cut\n", "clnl 1 2 1": "1,0 0,0 cut\n", "xlnl 1 2 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n",
    "alnl 1 2 1": "1,1 1,0 1,0 0,1 0,0 0,0 exhausted\n", "slnt 1 2 1": "1,0:0:10 0,0:0:11 cut\n", "sl1l 1 2 1": "0,1 0,0 0,0 exhausted\n", "sbnl 1 2 1": "1,1 1,0 0,1 0,0 exhausted\n",
    "scnl 1 3 1": "1,1 1,0 0,1 0,0 0,0 exhausted\n", "stnl 1 2 1": "1,1 1,0 0,0 exhausted\n", "ttnl 1 2 1": "not a request\n", "sonl 0 0 1": "0,0 exhausted\n", "suns 0 0 3": "exhausted 3 0 0\n",
    "vlns 0 0 7": "7\n", "vtns 0 0 7": "3\n", "vons 0 0 8": "8\n", "vuns 0 0 8": "4\n",
    "sxns 1 9 1": "not a request\n", "slxs 1 9 1": "not a request\n", "slnx 1 9 1": "not a request\n", "clnt 1 9 1": "not a request\n", "slns 1 9": "not a request\n"}


ENGINES: Final = "fscxa"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(4) for n in range(12)]
    return [Request(e, q, p, n, before, d, t) for p, n in sizes for q in "lbctou" if p < 3 or q not in "ou" for before in "n1" for e in ENGINES for d, t in (("s", 2), ("l", 1), ("t", 1))]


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


# Each is put in the place of the client that the program calls, so that no proof stands in the way.
CALL: Final = "engine 's' q p n = just (shareᴸ (given q p) λ t δ → source-pairs (asked q) n δ t)"
FAULTS: Final = (
    ("the verdict isn't asked", "source-pairs true n δ t"),
    ("every second number gets the whole limit", "fixed (asked q) n δ t"),
    ("the caller's evidence isn't asked for: all arguments are called plain", "source-pairs (split 0 (term q) (Still (context q))) n δ t"))
HELPERS: Final = """
  where
  fixed : Bool → Nat → Decisions → Pairᴸ → Pairs
  fixed true  n δ t = shared-once n n δ (field₁ t) (field₂ t)
  fixed false n δ t = source-pairs false n δ t"""


def fault(name: str, ways: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA22N" / "Program.agda"
        text = source.read_text()
        if text.count(CALL) != 1:
            fail(f"the place to change isn't there once: {CALL}")
        source.write_text(text.replace(CALL, f"engine 's' q p n = just (shareᴸ (given q p) λ t δ → {ways}){HELPERS}"))
        found = wrong(build(root), "s")        # the other engines aren't changed
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
PLAN: Final = [
    *(R(e, "l", p, 3 * p, times=t) for p, t in ((1, 4000), (6, 200), (24, 6), (60, 1)) for e in ENGINES),     # two draws
    *(R(e, "o", p, 9 * p, times=t) for p, t in ((1, 2000), (4, 5)) for e in ENGINES),                         # an open term, two arguments
    *(R(e, "u", p, 9 * p, times=t) for p, t in ((1, 2000), (4, 5)) for e in "fsca"),                          # the same with one argument
    *(R(e, "c", p, 3 * p, times=t) for p, t in ((1, 4000), (12, 10)) for e in "fsca"),                        # a shared argument
    *(R(e, "t", p, 2 * p, times=t) for p, t in ((1, 4000), (60, 5)) for e in "fsca"),                         # a dependent draw
    *(R(e, "l", 60, n, times=t) for n, t in ((6, 20), (60, 2)) for e in ENGINES),                             # limits that cut
    *(R("v", q, 0, 0, times=200000) for q in "lbctou")]                                                       # verdicts only
MEMORY: Final = [R(e, "l", 60, 180) for e in ENGINES]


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

COUNTED: Final = {"Kics.Runtime": ("search", "sameID"), "CA20L.Priced": ("walk", "gather"), "CA21N.Client": ("at-answers",), "CA13I.Keys": ("known",), "CA21N.Split": ("split", "no-common", "gathered")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca22n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [*(R(e, "l", 24, 72) for e in ENGINES), *(R(e, "l", 24, 24) for e in ENGINES), *(R(e, "o", 3, 27) for e in ENGINES), *(R(e, q, p, n) for q, p, n in (("u", 3, 27), ("c", 12, 36), ("t", 24, 48)) for e in "fsca")]:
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
