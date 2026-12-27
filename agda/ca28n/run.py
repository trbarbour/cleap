#!/usr/bin/env python3
"""Step CA28N: the work of CA25O's client before its first answer, and its bound. Compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA28N.md). Run by hand; the study's check covers
agda/clients/CA28N and agda/test/refused/CA28N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28n/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28n/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28n/run.py count'                 calls in the compiled landed client (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28n/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca28n/run.py work                                                       the account's counts for the measured requests
    python3 agda/ca28n/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the ways of the landed trees are listed by CA24N's account.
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
    sys.exit(f"ca28n: {message}")


BIG: Final = 1000000000


@dataclass(frozen=True)
class Request:
    engine: str        # g, w, W, 2 or m
    query: str         # l, c, t, r, s, u or z
    more: str          # b or a
    p: int
    n: int
    j: int             # the client goes on only from first numbers up to this one, or from this one on
    q: int = 0         # the choices in the client's own tree
    before: str = "n"  # n, 0 or 1
    demand: str = "1"  # 1, s, l or k
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.more}{self.before}{self.demand} {self.p} {self.n} {self.j} {self.q} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. The ways of both trees are listed and joined, without a search. A node is what the ways through it have in common. The
# ways are in the order of the search, so the nodes visited up to some way are those of the ways up to it.

Step = tuple[object, bool]
Way = tuple[tuple[Step, ...], int | None]
Marked = tuple[tuple[Step, ...], int | None, tuple[int, ...]]     # with a number for each node of the way


def behind(p: int, key: str, value: int | None) -> list[Way]:
    past: tuple[Step, ...] = tuple(((key, k), True) for k in range(p))
    return [*(((*past[:k], ((key, k), False)), None) for k in range(p)), (past, value)]


def both(query: str, p: int) -> tuple[list[Way], list[Way]]:
    match query:
        case "s":
            return behind(p, "x", 0), [((), 0)]
        case "u" | "z":
            return d.digits(3, "x"), behind(p, "y", 0 if query == "u" else None)
        case _:
            return d.both(query, p)


def marked(ways: list[Way]) -> list[Marked]:
    """Ways that begin alike share the numbers of these nodes."""
    numbers: dict[tuple[int, object, bool], int] = {}
    out: list[Marked] = []
    for steps, value in ways:
        nodes = [0]
        for key, bit in steps:
            nodes.append(numbers.setdefault((nodes[-1], key, bit), len(numbers) + 1))
        out.append((steps, value, tuple(nodes)))
    return out


@cache
def trees(query: str, p: int) -> tuple[list[Marked], list[Marked]]:
    first, second = both(query, p)
    return marked(first), marked(second)


def follow(way: Marked, past: dict[object, bool], fuel: int, seen: set[int]) -> tuple[int, dict[object, bool] | None, bool]:
    """How many new nodes a walk sees on this way, the decisions at its end if it gets there, and whether the fuel ended it"""
    steps, _, nodes = way
    now, before = dict(past), len(seen)
    for k, (key, bit) in enumerate(steps):
        seen.add(nodes[k])
        if key not in now and len(now) - len(past) == fuel:
            return len(seen) - before, None, True
        if now.setdefault(key, bit) != bit:
            return len(seen) - before, None, False
    seen.add(nodes[-1])
    return len(seen) - before, now, False


@dataclass(frozen=True)
class Account:
    status: str
    answers: tuple[tuple[int, int], ...]
    work: int       # before the first answer, or in all
    refused: int    # pairs before the first answer, or in all
    search: int     # the nodes of both trees in that work


@cache
def account(query: str, more: str, p: int, n: int, j: int, q: int, before: str, whole: bool = True) -> Account:
    """Not `whole`: up to the first answer only. The status is then unknown."""
    first, second = trees(query, p)
    past: dict[object, bool] = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    answers: list[tuple[int, int]] = []
    cut = False
    work = refused = search = 0
    visited: set[int] = set()
    for way in first:
        new, after, stopped = follow(way, past, n, visited)
        cut = cut or stopped
        if not answers:
            work, search = work + new, search + new
        if after is None or way[1] is None:
            continue
        left = n - (len(after) - len(past))
        seen: set[int] = set()
        for other in second:
            new, end, stopped = follow(other, after, left, seen)
            cut = cut or stopped
            if not answers:
                work, search = work + new, search + new
            if end is None or other[1] is None:
                continue
            spare = left - (len(end) - len(after))
            # The client's q choices are all on one key. The first of them needs a unit, and its failure is seen. The others are decided.
            goes = q == 0 or spare > 0
            cut = cut or not goes
            if not answers:
                work += 1 if q == 0 or not goes else q + 2
            if goes and (way[1] <= j if more == "b" else way[1] >= j):
                answers.append((way[1], other[1]))
                if not whole:
                    return Account("", tuple(answers), work, refused, search)
            elif not answers:
                refused += 1
    return Account("cut" if cut else "exhausted", tuple(answers), work, refused, search)


def bound(a: Account, q: int) -> int:
    """The theorem's, with the size of the client's tree as the price of a pair: q choices with a failure each, and the last leaf"""
    size = 2 * q + 1
    return a.search + a.refused * size + size


def expected(r: Request) -> str:
    a = account(r.query, r.more, r.p, r.n, r.j, r.q, r.before, r.demand in "sl")
    match r.demand:
        case "k":
            if a.work > bound(a, r.q):
                fail(f"the bound is broken by the account itself: {r}: {a}")
            return f"{a.work} {a.refused} {a.search}\n" * r.times if r.engine == "m" else "not a request\n"
        case "l":
            return ("".join(f"{x},{y} " for x, y in a.answers) + a.status + "\n") * r.times
        case "1":
            how, found = "exhausted", a.answers[:1]
        case _:
            how, found = a.status, a.answers
    return f"{how} {r.times * len(found)} {r.times * sum(x for x, _ in found)} {r.times * sum(y for _, y in found)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca28n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca28n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "msbnk 0 9 0 0 1": "3 0 2\n", "msbnk 1 9 0 0 1": "5 0 4\n", "msbnk 3 9 0 0 1": "9 0 8\n", "msank 3 9 1 0 1": "9 1 8\n", "msbnk 3 2 0 0 1": "5 0 5\n", "msbnl 3 2 0 0 1": "cut\n", "msbnk 3 0 0 0 1": "1 0 1\n",
    "msb0k 2 9 0 0 1": "2 0 2\n", "msb1k 2 9 0 0 1": "6 0 5\n", "msbnk 0 9 0 1 1": "5 0 2\n", "msbnk 0 9 0 2 1": "6 0 2\n", "msbnk 0 0 0 2 1": "3 1 2\n", "msbnl 0 0 0 2 1": "cut\n",
    "mubnk 0 9 7 0 1": "6 0 5\n", "muank 0 9 1 0 2": "9 1 7\n9 1 7\n", "mubnk 1 9 7 0 1": "8 0 7\n", "mzbnk 0 9 7 0 1": "23 0 23\n", "mzbnl 0 9 7 0 1": "exhausted\n", "muank 0 9 9 0 1": "31 8 23\n",
    "wuanl 0 9 6 0 1": "6,0 7,0 exhausted\n", "Wuan1 0 9 6 0 2": "exhausted 2 12 0\n", "2uans 0 9 6 1 1": "exhausted 2 13 0\n",
    "gsbnk 1 9 1 1 1": "not a request\n", "xsbns 1 9 1 1 1": "not a request\n", "wxbns 1 9 1 1 1": "not a request\n", "wsxns 1 9 1 1 1": "not a request\n", "wsbxs 1 9 1 1 1": "not a request\n", "wsbnx 1 9 1 1 1": "not a request\n", "wsbns 1 9 1 1": "not a request\n"}

ENGINES: Final = "gwW2m"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(4) for n in (0, 1, 2, 4, 9)]
    asked = [("b", BIG), ("b", 0), ("a", 1), ("a", BIG)]      # every pair, the least first number only, all but it, and none
    return [Request(e, query, more, p, n, j, q, before, demand, 2 if demand in "s1" else 1) for p, n in sizes for query in "lctrsuz" if p < 3 or query != "r" for before in "n01" for e in ENGINES
            for more, j in asked for q in (0, 3) for demand in ("s1lk" if e == "m" else "s1l")]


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
    asked = {r for r in small() if r.demand == "k"}
    exact = sum((a := account(r.query, r.more, r.p, r.n, r.j, r.q, r.before, False)).work == bound(a, r.q) for r in asked)
    print(f"compared: {len({r.text() for r in small()} | set(BY_HAND))} requests, {len(BY_HAND)} of them with results written by hand; none differs", flush=True)
    print(f"the bound: no count of {len(asked)} is above it, and {exact} are equal to it", flush=True)


# Each replaces a part of a copy of the definitions. The proofs would refuse them. They are in other modules, which the program doesn't
# import.
TAKEN: Final = "taken f others r p (done q)    = ask f others r (both p q)"
FAULTS: Final = (
    ("nothing is changed", "Later.agda", TAKEN, TAKEN, 0),
    ("the nodes of the first tree aren't counted", "Later.agda", "ask f others (step r)   p = work (ask f others r p)", "ask f others (step r)   p = ask f others r p", 1),
    ("a failure costs nothing", "Later.agda", "road keep n own ε fail           p next = step (next p)", "road keep n own ε fail           p next = next p", 1),
    ("the work at a refused pair is forgotten", "Later.agda", "served f others r p (work l)  = work (served f others r p l)", "served f others r p (work l)  = served f others r p l", 1),
    ("a split that can't be paid costs one more", "Later.agda", "roadC keep nothing      zero    own ε i l r p next = next cut", "roadC keep nothing      zero    own ε i l r p next = step (next cut)", 1),
    ("the end of the client at a refused pair is forgotten", "Later.agda", TAKEN, TAKEN.replace("(both p q)", "p"), 1),
    ("the search is counted up to the last refused pair only", "Later.agda", "upstream (suc k) (here x r) = upstream k r", "upstream (suc zero) (here x r) = zero\nupstream (suc k) (here x r) = upstream k r", 1),
    ("the second tree is searched with the caller's decisions", "Client.agda", "shareᴸ (made x ++ δ) λ ε", "shareᴸ δ λ ε", 1))


def fault(name: str, module: str, part: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA28N" / module
        text = source.read_text()
        if text.count(part) != 1:
            fail(f"the part to change isn't there once: {part}")
        source.write_text(text.replace(part, instead))
        found = wrong(build(root), "m")            # the other engines are landed
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring. Every request asks for the first answer.

R = Request


def asking(engines: str, query: str, more: str, p: int, j: int, q: int, times: int) -> list[Request]:
    return [R(e, query, more, p, 5000, j, q, times=times) for e in engines]


PLAN: Final = [
    R("w", "s", "b", 0, 1, 0),                                                                                   # hardly more than the start of the program
    *(r for j, times in ((BIG, 400), (39, 40), (30, 10), (0, 2), (-1, 2)) for r in (asking("gwm2", "l", "b", 40, j, 0, times) if j >= 0 else asking("gwm2", "l", "a", 40, BIG, 0, times))),
    *(r for q, times in ((10, 40), (100, 10), (1000, 2)) for r in asking("wm", "l", "b", 40, 39, q, times)),      # 861 pairs are refused, and each costs q + 2
    *(r for p, times in ((50, 200), (200, 10), (800, 1)) for r in asking("gwm", "s", "b", p, 0, 0, times)),     # p failures, then the only pair
    *(r for p, times in ((50, 40), (200, 2), (800, 1)) for r in asking("wm", "z", "b", p, BIG, 0, times))]      # no pair at all
MEMORY: Final = [R(e, *x) for x in (("l", "b", 40, 5000, 0), ("l", "a", 40, 5000, BIG), ("s", "b", 800, 5000, 0)) for e in "gwm"]


def works() -> None:
    print("request | work before the first answer | nodes of both trees | pairs refused | the bound")
    for r in PLAN:
        if r.engine == "w":
            a = account(r.query, r.more, r.p, r.n, r.j, r.q, r.before, False)
            print(f"{r.query}{r.more} {r.p} {r.j} {r.q} | {a.work} | {a.search} | {a.refused} | {bound(a, r.q)}")


def measure(program: Path, samples: int, raw: Path, plan: list[Request]) -> None:
    wanted = {r: expected(r) for r in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in plan if turn % 2 else reversed(plan):
                sample = f.run(program, r.text())
                if sample is None or sample.output != wanted[r]:
                    fail(f"'{r.text()}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {wanted[r]!r}")
                if turn:
                    table.writerow([turn, r.text(), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured: {len(plan)} requests, one warm-up and {samples} rounds, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | elapsed ms, median (range) | allocated MB")
    for request, rows in ((r.text(), groups[r.text()]) for r in PLAN if r.text() in groups):
        print(f"{request} | {b.spread([1000 * float(row['elapsed s']) for row in rows])} | {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def memory(program: Path) -> None:
    print("request | resident MiB, default flags | live MB, sampled | collections in that run")
    for r in MEMORY:
        resident, _ = b.peak(program, r.text(), expected(r))
        _, seen = b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        print(f"{r.text()} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Counting calls in the compiled program

COUNTED: Final = {"CA23R.Streams": ("successes", "through"), "CA13A.Stream": ("walk",), "Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather",), "CA22K.Condition": ("trimmed",)}


COUNTS: Final = (("l", "b", 12, 12, 0), ("l", "b", 12, 11, 0), ("l", "b", 12, 0, 0), ("l", "a", 12, BIG, 0), ("l", "b", 12, 11, 10), ("c", "b", 12, 0, 0), ("s", "b", 50, 0, 0), ("z", "b", 50, BIG, 0))


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca28n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places) + " | first three | the account")
    for r in [r for query, more, p, j, q in COUNTS for r in asking("wW2", query, more, p, j, q, 1)]:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=r.text() + "\n", cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(r):
                fail(f"'{r.text()}' differs")
            ticks = {m: [int(x) for x in xs.split(",")] for m, xs in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())}
        calls = [ticks[m][k] if m in ticks else 0 for (m, _), k in places.items()]
        work = account(r.query, r.more, r.p, r.n, r.j, r.q, r.before, False).work
        if r.engine == "w" and (sum(calls[:3]) != work or any(calls[4:])):
            fail(f"'{r.text()}': the calls are {calls}, and the account has {work}")
        print(f"{r.text()} | " + " | ".join(map(str, calls)) + f" | {sum(calls[:3])} | {work}", flush=True)


def main() -> None:
    match sys.argv[1:]:
        case ["table", raw]:
            table_of(Path(raw))
            return
        case ["work"]:
            works()
            return
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "memory" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault, work or table <raw.csv>")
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
                measure(program, int(rounds), Path(raw), PLAN)


if __name__ == "__main__":
    main()
