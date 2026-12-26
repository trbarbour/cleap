#!/usr/bin/env python3
"""Step CA19L: one private record of a finished round, read by the callers that fit it, compiled, compared with an account that
shares no code with it, and measured (doc/reports/REPORT-CA19L.md). Run by hand; the study's check covers agda/clients/CA19L and
agda/test/refused/CA19L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca19l/run.py check'                 every engine, small sizes; 1 minute
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19l/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19l/run.py memory'                the sizes of the record, and live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19l/run.py fault'                 wrong records; the check must see them
    python3 agda/ca19l/run.py opportunity                                                how many callers of a landed query could hit, by the account
    python3 agda/ca19l/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, and how its memory is read is CA13B's.
"""
import csv
import importlib.util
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
    sys.exit(f"ca19l: {message}")


@dataclass(frozen=True)
class Request:
    engine: str       # f, k, m, u or h
    callers: str      # n, w, t, s, e, l or r
    demand: str       # 1, 2, s or r
    p: int
    n: int
    g: int = 0
    q: int = 1000000000

    def text(self) -> str:
        return f"{self.engine}{self.callers}{self.demand} {self.p} {self.n} {self.g} {self.q}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. The trees are written from the source `upTo n`, which is n or, on the right, a number up to n - 1. A key is
# the draw and how deep in it the choice is, so the draw that is made for each bound has the same keys.

Key = tuple[str, int]
Past = tuple[tuple[Key, bool], ...]


@dataclass(frozen=True)
class Choice:
    key: Key
    left: Callable[[], "Node"]
    right: Callable[[], "Node"]


Node = int | Choice


def draw(name: str, m: int, then: Callable[[int], Node], depth: int = 0) -> Node:
    return then(0) if m == 0 else Choice((name, depth), lambda: then(m), lambda: draw(name, m - 1, then, depth + 1))


def first_number(p: int) -> Node:
    return draw("x", p, lambda v: v)


def second_number(p: int, bound: str = "bound") -> Node:
    return draw(bound, p, lambda m: draw("y", m, lambda v: v))


@dataclass
class Round:
    """Of one search under some past decisions. A place is the whole way from the root, and the own list has the search's decisions only."""
    answers: list[tuple[int, str, tuple[tuple[Key, bool], ...]]] = field(default_factory=list)
    waits: list[tuple[Choice, str, tuple[tuple[Key, bool], ...]]] = field(default_factory=list)
    asked: list[tuple[Key, bool | None]] = field(default_factory=list)

    def go(self, node: Node, fuel: int, place: str, own: Past, past: dict[Key, bool]) -> None:
        if not isinstance(node, Choice):
            self.answers.append((node, place, own))
            return
        mine = dict(own).get(node.key)
        if mine is None:
            mine = past.get(node.key)
            self.asked.append((node.key, mine))
        if mine is not None:
            self.go((node.right if mine else node.left)(), fuel, place + "01"[mine], own, past)
        elif fuel == 0:
            self.waits.append((node, place, own))
        else:
            for side, next_node in ((False, node.left), (True, node.right)):
                self.go(next_node(), fuel - 1, place + "01"[side], (*own, (node.key, side)), past)


@cache
def searched(which: str, p: int, limit: int, past: Past) -> Round:
    found = Round()
    tree = {"x": first_number, "y": second_number, "t": lambda p: second_number(p, "x")}[which](p)
    found.go(tree, limit, "", (), dict(past))
    return found


@cache
def raised(which: str, p: int, limit: int, g: int, past: Past) -> Round:
    found = Round()
    for node, place, own in searched(which, p, limit, past).waits:
        for side, next_node in ((False, node.left), (True, node.right)):
            found.go(next_node(), g, place + "01"[side], (*own, (node.key, side)), dict(past))
    return found


def distinct(asked: list[tuple[Key, bool | None]]) -> list[tuple[Key, bool | None]]:
    """Each question at its last place."""
    return list(reversed(dict.fromkeys(reversed(asked))))


def which(r: Request) -> str:
    return {"s": "x", "t": "t"}.get(r.callers, "y")


def callers(r: Request) -> list[tuple[int, Past]]:
    match r.callers:
        case "n" | "w" | "t":
            own = [own for _, _, own in searched("x", r.p, r.n if r.callers == "w" else r.p, ()).answers]
            return [(r.n - len(o) if r.callers == "w" else r.n, o) for o in own]
        case "s":
            return [(r.n, own) for _, _, own in searched("y", r.p, 2 * r.p + 1, ()).answers]
        case "e" | "l" | "r":
            key = distinct(searched("y", r.p, r.n, ()).asked)[0 if r.callers == "e" else -1][0]
            return [(limit, (*past, (key, (j % 2 == 1) != (r.callers == "r")))) for j, (limit, past) in enumerate(callers(Request("f", "n", "1", r.p, r.n)))]
    fail(f"no callers {r.callers}")


def relevant(r: Request, past: Past) -> Past:
    """What the tree can see of it."""
    return past if r.callers == "t" else tuple((k, v) for k, v in past if (k[0] == "x") == (which(r) == "x"))


def hits(r: Request) -> int:
    """With the first caller's record kept."""
    (limit, past), *others = callers(r)
    asked = distinct(searched(which(r), r.p, limit, relevant(r, past)).asked)
    return sum(n == limit and all(dict(p).get(key) == found for key, found in asked) for n, p in others)


def expected(r: Request) -> str:
    given, tree = callers(r), which(r)
    match r.demand:
        case "s":
            limit, past = given[0]
            one = searched(tree, r.p, limit, relevant(r, past))
            return " ".join(map(str, (len(one.asked), len(distinct(one.asked)), len(one.answers), sum(len(own) for _, _, own in one.answers), len(one.waits),
                                      sum(len(own) for _, _, own in one.waits), hits(r)))) + f" of {len(given) - 1}\n"
        case "r":
            replies = ("".join(f"{v}@{place} " for v, place, _ in searched(tree, r.p, limit, relevant(r, past)).answers) for limit, past in given)
            return "".join(f"{j}: {reply}; " for j, reply in enumerate(replies)) + "end\n"
    count = total = waiting = decisions = 0
    for limit, past in given:
        seen = relevant(r, past)
        one = searched(tree, r.p, limit, seen)
        found = [v for v, _, _ in one.answers]
        if r.demand == "2":
            one = raised(tree, r.p, limit, r.g, seen)
            found += [v for v, _, _ in one.answers]
        count, total, waiting = count + len(found), total + sum(found), waiting + len(one.waits)
        decisions += sum(len(own) + len(past) for _, _, own in one.waits)
    return f"{count} {total} {waiting} {decisions}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca19l", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# Written by hand from the meaning of the requests, not from a run. With p = 1 the second number is 1, 0 or 0, at the prices
# 2, 2 and 1. The callers have decided one key each.
BY_HAND: Final = {
    "fn1 1 0 0 99": "0 0 2 2\n", "kn1 1 0 0 99": "0 0 2 2\n", "kn1 1 1 0 99": "2 0 2 4\n", "kn1 1 2 0 99": "6 2 0 0\n",
    "fn2 1 0 0 99": "2 0 2 4\n", "hn2 1 0 0 99": "2 0 2 4\n", "kn2 1 0 1 99": "6 2 0 0\n",
    "fnr 1 2 0 99": "0: 1@00 0@01 0@1 ; 1: 1@00 0@01 0@1 ; end\n", "knr 1 2 0 99": "0: 1@00 0@01 0@1 ; 1: 1@00 0@01 0@1 ; end\n",
    "kns 1 2 0 99": "2 2 3 5 0 0 1 of 1\n", "kns 1 0 0 99": "1 1 0 0 1 0 1 of 1\n",
    "kn1 1 0 0": "not a request\n", "xn1 1 0 0 99": "not a request\n", "kx1 1 0 0 99": "not a request\n", "hw2 1 2 0 99": "not a request\n"}


def small() -> list[Request]:
    found = []
    for p in range(1, 5):
        for n in range(2 * p + 2):
            for c in "nwtselr":
                if c == "w" and not callers(Request("f", c, "1", p, n)):
                    continue
                found += [Request(e, c, "1", p, n) for e in "fkm"] + [Request(e, c, "r", p, n) for e in "fk"] + [Request("k", c, "s", p, n)]
                found += [Request(e, c, "2", p, n, g) for g in (0, 2) for e in ("fkm" if c == "w" else "fkmh")]
                if c in "ns":
                    found += [Request("u", c, d, p, n) for d in "1r"]
    return found


def wrong(program: Path) -> list[str]:
    """The requests that aren't answered as expected."""
    work = [*BY_HAND.items(), *((r.text(), expected(r)) for r in small())]

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"

    with ThreadPoolExecutor(4) as pool:
        found = [bad for bad in pool.map(differs, work) if bad]
    print(f"compared: {len(work)} requests, of which {len(BY_HAND)} have results written by hand; {len(found)} differ", flush=True)
    return found


def check(program: Path) -> None:
    if found := wrong(program):
        fail("\n".join(found[:5]))
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA19L").glob("*.hs"))
    if (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail("a proof library or a translated module is compiled")
    print(f"compiled: of this step {', '.join(own)}", flush=True)


# Each is one change of one line of the measured program, and Agda accepts each of them, since the program states no theorem.
FAULTS: Final = (("a record is read without its check", "Program", "  go r (d ∷ ds) s = go′ (fits r (fst d) (snd d)) r d ds s", "  go r (d ∷ ds) s = go′ true r d ds s"),
                 ("the old caller's path is copied", "Program", "  read r ε = restored [] ε (page (for-it r))", "  read r ε = restored [] (made (for-it r)) (page (for-it r))"),
                 ("labelled replies are those of the first caller", "Program", "    by false r d = resume q (start (fst d) (snd d) t′)", "    by false r d = restored [] (snd d) (page (for-it r))"))


def fault(root: Path) -> None:
    for name, module, old, new in FAULTS:
        file = root / "clients" / "CA19L" / f"{module}.agda"
        text = file.read_text()
        if text.count(old) != 1:
            fail(f"the fault was not put in: {name}")
        file.write_text(text.replace(old, new))
        found = wrong(build(root))
        file.write_text(text)
        if not found:
            fail(f"not noticed: {name}")
        print(f"{name}: noticed; {found[0]}", flush=True)


def opportunity() -> None:
    """Inside ONE search of `loose p` with one limit, and with a client that gives every caller the same limit."""
    print("p | limit | callers | one limit for all: hits | what is left of one limit: hits of the first record | neighbours alike | rounds that leave nothing")
    for p in (2, 4, 8, 16, 32):
        for n in (p, 2 * p, 3 * p):
            same, left = Request("k", "n", "1", p, n), Request("k", "w", "1", p, n)
            limits = [limit for limit, _ in callers(left)]
            print(f"{p} | {n} | {len(callers(same))} | {hits(same)} | {hits(left)} of {len(limits) - 1} | {sum(x == y for x, y in zip(limits, limits[1:]))} | "
                  f"{sum(not searched('y', p, limit, ()).waits for limit in limits)}")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
PLAN: Final = [
    *(R(e, "n", "1", 60, n) for n in (30, 60, 120) for e in "fkmu"),       # equal limits: every caller fits
    *(R(e, "w", "1", 60, n) for n in (120, 180) for e in "fkm"),           # what is left of one limit
    *(R(e, "t", "1", 60, 60) for e in "fkm"),                              # callers that differ in what is asked
    *(R(e, c, "1", 60, n) for c in "elr" for n in (60, 120) for e in "fkm"),  # some hits, or none
    *(R(e, "s", "1", 60, n) for n in (30, 60) for e in "fkmu"),            # a small tree and many callers
    *(R(e, "n", "2", 60, 10, 19) for e in "fkmh"), *(R(e, "r", "2", 60, 10, 19) for e in "fkmh")]   # another round
MEMORY: Final = [R(e, "n", "1", p, 2 * p) for p in (30, 60, 90) for e in "fk"]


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
    print("request | questions, kept, answers, their decisions, waiting, their decisions, hits")
    for r in dict.fromkeys(R("k", r.callers, "s", r.p, r.n) for r in [*PLAN, *MEMORY]):
        done = f.run(program, r.text())
        if done is None or done.output != expected(r):
            fail(f"'{r.text()}' differs")
        print(f"{r.text()} | {done.output.strip()}")


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" | "fault"]:
            pass
        case ["opportunity"]:
            opportunity()
            return
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `fault`, `opportunity`, `table <raw.csv>`, or `measure <samples, at least 7> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca19l"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        if sys.argv[1] == "fault":
            fault(root)
            return
        program = build(root)
        match sys.argv[1]:
            case "memory":
                memory(program)
            case _:
                check(program)
                if samples:
                    measure(program, samples, raw)


if __name__ == "__main__":
    main()
