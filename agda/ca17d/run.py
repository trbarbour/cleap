#!/usr/bin/env python3
"""Step CA17D: the search that keeps what waits (CA14G's `Keep`), with lists and with compressed stores, compiled in one
program, compared with an account that shares no code with it, and measured (doc/reports/REPORT-CA17D.md). Run by hand; the
study's check covers agda/clients/CA17D and agda/test/refused/CA17D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca17d/run.py check'                 answers, what is pending, waits and is kept; 2 minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca17d/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds; 5 minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca17d/run.py memory'                counts, live and resident memory, not timed; 2 minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca17d/run.py fault'                 three wrong searches; the check must see them
    python3 agda/ca17d/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the trees and prices of the generated programs are
theirs and CA14G's.
"""
import csv
import importlib.util
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator, Mapping
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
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
g: Final = landed("ca14g")
b: Final = g.b
f: Final = g.f
Choice = b.Choice
Answer = tuple[int, ...]
ENGINES: Final = {"l": "lists", "c": "compressed"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca17d: {message}")


@dataclass(frozen=True)
class Work:
    member: str       # t, u, c, a, b, d or s
    p: int
    m: int
    h: int
    n: int = 0        # the first limit

    def text(self, engine: str, demand: str, k: int, q: int) -> str:
        return f"{engine}{self.member}{demand} {self.p} {self.m} {self.h} {self.n} {k} {q}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. The answers of large requests come from prices: those of CA10F's inequalities, or of the tree's shape. For
# small ones a recursive walk over the tree says after each transition what is pending, what waits, and which decisions
# each of these has. It has no store: a trie's nodes are counted from the set of its keys.

def key(member: str, d: int, h: int) -> str:
    """CA17D.Workloads: the key at depth d, written from its first bit."""
    if member == "d":
        return "0" * h + "1" * d + "0"
    word = "0"
    for e in range(d):
        x = (e ** 3 + 5 * e) % 1009
        word = ("01" if member == "a" else f"{x % 2}{x // 2 % 2}") + word
    return word


def tree(w: Work) -> object:
    match w.member:
        case "t" | "u" | "c":
            return b.tree(w.member, w.p, w.h)
        case "s":
            return g.tree("h", w.p, w.m)
    keys = [key(w.member, d, w.h) for d in range(w.p)]

    def grow(d: int, v: int) -> object:
        if d == w.p:
            return Choice(keys[0], lambda: (2 * v,), lambda: (2 * v + 1,))
        if d < w.m:
            return Choice(keys[d], lambda: grow(d + 1, v), lambda: None)
        return Choice(keys[d], lambda: grow(d + 1, 2 * v), lambda: grow(d + 1, 2 * v + 1))

    return grow(0, 0) if keys else (0,)


def by_price(w: Work) -> list[Answer]:
    """All answers in the order of the search with limits 0, 1, 2 ..."""
    if w.member in "abd":              # all at one price; the first choice is read again at the end
        if w.p == 0:
            return [(0,)]
        high = max(w.p - w.m, 0)
        return [(2 * v + (w.m == 0 and v >= 2 ** (high - 1)),) for v in range(2 ** high)]
    priced = g.priced("h" if w.member == "s" else w.member, w.p, w.m if w.member == "s" else w.h)
    return [answer for answer, _ in sorted(priced, key=lambda pair: pair[1])]


Past = Mapping[str, bool]


def nodes(past: Past) -> int:
    names = sorted(past)
    return len({os.path.commonprefix(pair) for pair in zip(names, names[1:])} | past.keys())


@dataclass(frozen=True)
class After:
    """One transition, and what there is after it."""
    answer: Answer | None
    pending: tuple[Past, ...]
    waiting: tuple[Past, ...]


def visits(node: object, fuel: int, past: Past, beyond: tuple[Past, ...]) -> Iterator[tuple[Answer | None, tuple[Past, ...], tuple[object, Past] | None]]:
    if not isinstance(node, Choice):
        yield node, beyond, None
    elif node.name in past:
        yield None, (past, *beyond), None
        yield from visits((node.right if past[node.name] else node.left)(), fuel, past, beyond)
    elif fuel == 0:
        yield None, beyond, (node, past)
    else:
        left, right = {**past, node.name: False}, {**past, node.name: True}
        yield None, (left, right, *beyond), None
        yield from visits(node.left(), fuel - 1, left, (right, *beyond))
        yield from visits(node.right(), fuel - 1, right, beyond)


def walk(w: Work) -> list[After]:
    found: list[After] = []
    parts: list[tuple[object, Past]] = [(tree(w), {})]
    fuel = w.n
    while parts:
        left: list[tuple[object, Past]] = []
        for j, (node, past) in enumerate(parts):
            for answer, pending, waits in visits(node, fuel, past, tuple(q for _, q in parts[j + 1:])):
                if waits:
                    left.append(waits)
                found.append(After(answer, pending, tuple(q for _, q in left)))
        parts = [side for node, past in left for side in ((node.left(), {**past, node.name: False}), (node.right(), {**past, node.name: True}))]
        fuel = 0
        if parts:                       # a new round takes one transition
            found.append(After(None, tuple(q for _, q in parts), ()))
    return found


walks: dict[Work, list[After]] = {}


def walked(w: Work) -> list[After]:
    if w not in walks:
        found = walk(w)
        # A first limit above 0 can bring dear answers earlier, so then only the multiset is compared.
        mine, theirs = [a.answer for a in found if a.answer is not None], by_price(w)
        if (mine if w.n == 0 else sorted(mine)) != (theirs if w.n == 0 else sorted(theirs)):
            fail(f"the walk over {w} doesn't have the answers that the prices say")
        walks[w] = found
    return walks[w]


def traced(w: Work, k: int, q: int) -> str:
    left = list(walked(w))
    parts = []
    while True:
        chunk: list[Answer] = []
        used = 0
        while used < min(q, len(left)) and len(chunk) < k:
            if (answer := left[used].answer) is not None:
                chunk.append(answer)
            used += 1
        last = left[used - 1]
        left = left[used:]
        parts.append("".join(g.shown(a) + " " for a in chunk) + f"| {len(last.pending)} {len(last.waiting)}")
        if not left:
            return "; ".join(parts) + "\n"


def counted(engine: str, w: Work) -> str:
    size = len if engine == "l" else nodes
    seen = walked(w)
    return (f"{len(seen)} {max(len(a.pending) for a in seen)} {max(len(a.waiting) for a in seen)} "
            f"{max(sum(map(size, (*a.pending, *a.waiting))) for a in seen)}\n")


def totals(w: Work) -> str:
    every = by_price(w)
    return f"exhausted {len(every)} {sum(map(sum, every))}\n"


def first(w: Work) -> str:
    """With limits from 0 in steps of one."""
    return g.shown(by_price(w)[0]) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca17d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# Written by hand from the meaning of the requests, not from a run.
BY_HAND: Final = {
    "uv 2 0 0 0 1 9": "exhausted 3 3", "u1 2 0 0 0 1 1": "2", "ut 2 0 0 0 1 1": "| 0 1; | 2 0; 2 | 1 0; | 0 1; | 2 0; 1 | 1 0; 0 | 0 0",
    "ut 2 0 0 0 9 9": "2 1 0 | 0 0", "ut 2 0 0 2 1 9": "2 | 1 0; 1 | 1 0; 0 | 0 0",
    # Two keys, `0` and `010`: no answer before both are decided, and then the first is read again.
    "av 2 0 0 0 1 9": "exhausted 4 14", "at 2 1 0 0 9 9": "0 2 | 0 0", "ak 1 0 0 0 1 1": "6 2 1 2",
    "uv 2 0 0 0 0 9": "not a request", "uv 2 0 0 0 1 0": "not a request", "xv 2 0 0 0 1 1": "not a request", "ux 2 0 0 0 1 1": "not a request", "uv 2 0 0 0 1": "not a request"}


def small() -> list[Work]:
    sizes = [("u", p, 0, 0) for p in range(5)] + [("t", p, 0, 0) for p in range(4)] + [("c", p, 0, h) for p in (0, 3) for h in (0, 5)] + \
            [("s", p, m, 0) for p in range(4) for m in range(4)] + [(e, p, m, 0) for e in "ab" for p in range(6) for m in range(p + 1)] + \
            [("d", p, m, h) for p in range(5) for m in (0, 1, 3) if m <= p for h in (0, 1, 4)]
    return [Work(member, p, m, h, n) for member, p, m, h in sizes for n in (0, 1, 4)]


def wrong(program: Path) -> list[str]:
    """The requests that aren't answered as expected."""
    work = [(engine + request, want + "\n") for request, want in BY_HAND.items() for engine in ENGINES]
    for w in small():
        for engine in ENGINES:
            work += [(w.text(engine, "t", k, q), traced(w, k, q)) for k, q in ((1, 1), (1, 1000), (2, 5), (100, 7), (100, 1000))]
            work += [(w.text(engine, "k", 1, 1), counted(engine, w)), (w.text(engine, "v", 3, 4), totals(w))]
            if w.n == 0:
                work.append((w.text(engine, "1", 1, 3), first(w)))

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"

    with ThreadPoolExecutor(4) as pool:
        found = [bad for bad in pool.map(differs, work) if bad]
    print(f"compared: {len(work)} requests, half of them to each search, {2 * len(BY_HAND)} with results written by hand; {len(found)} differ", flush=True)
    return found


def check(program: Path) -> None:
    if found := wrong(program):
        fail("\n".join(found[:5]))
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA17D").glob("*.hs"))
    if own != ["Machine", "Program", "Workloads"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: of this step {', '.join(own)}, and no proof", flush=True)


def fault(root: Path) -> None:
    """Each fault is one change of one line."""
    file = root / "clients" / "CA17D" / "Machine.agda"
    text = file.read_text()
    for name, old, new in (("the right side is opened with the left one's decision", "item g (put i true t) r ∷ k)", "item g (put i false t) r ∷ k)"),
                           ("what waits forgets its path", "state vs k (waits t i l r ∷ ws)", "state vs k (waits leaf i l r ∷ ws)"),
                           ("the open choice isn't paid for", "ask grow (suc k) q (search′ (grow g) (state vs (opened g ws []) []))", "ask grow (suc k) q (search′ (grow g) (state vs (opened (suc g) ws []) []))")):
        if text.count(old) != 1:
            fail(f"the fault was not put in: {name}")
        file.write_text(text.replace(old, new))
        found = wrong(build(root))
        if not found:
            fail(f"not noticed: {name}")
        print(f"{name}: noticed; {found[0]}", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

ALL: Final = 10 ** 9            # transitions allowed for a request: enough
SIZES: Final = [
    # for the lists: 1 024 paths over a stem; each key begins the next one
    Work("a", 10, 0, 0), Work("a", 110, 100, 0), Work("a", 410, 400, 0), Work("a", 1010, 1000, 0),
    # the same trees, and keys that soon part
    Work("b", 10, 0, 0), Work("b", 110, 100, 0), Work("b", 410, 400, 0), Work("b", 1010, 1000, 0),
    # and keys that part after 2 000 bits
    Work("d", 10, 0, 2000), Work("d", 60, 50, 2000),
    # generated: the shared triangle, and numbers up to 16 after 100 000 calls
    Work("t", 96, 0, 0), Work("c", 16, 0, 100000),
    # CA14G's: one answer of price 14 beside trees that only fail
    Work("s", 14, 40, 0)]
PLAN: Final = [(w, demand) for w in SIZES for demand in ("1v" if w.member != "s" else "1")]


def expected(w: Work, demand: str) -> str:
    return first(w) if demand == "1" else totals(w)


def measure(program: Path, samples: int, raw: Path) -> None:
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {f.TIME_LIMIT:.0f} s, heap {f.MEMORY_LIMIT}; "
          f"one warm-up, then {samples} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    want = {(w, demand): expected(w, demand) for w, demand in PLAN}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "engine", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for w, demand in PLAN if turn % 2 else reversed(PLAN):
                for engine in "lc" if turn % 2 else "cl":
                    request = w.text(engine, demand, 1, ALL)
                    sample = f.run(program, request)
                    if sample is None or sample.output != want[w, demand]:
                        fail(f"'{request}' prints {sample.output[:200] if sample else 'nothing'!r}")
                    if turn:
                        table.writerow([turn, engine, request[1:], f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured: {len(PLAN)} requests to each search, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    """The summary, from the raw samples alone."""
    groups: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault((row["request"], row["engine"]), []).append(row)
    print("request | elapsed ms, median (range): lists | compressed | compressed / lists | allocated MB: lists | compressed")
    for w, demand in PLAN:
        request = w.text("", demand, 1, ALL)
        times = [[1000 * float(row["elapsed s"]) for row in groups[request, engine]] for engine in ENGINES]
        sizes = [statistics.median(float(row["allocated MB"]) for row in groups[request, engine]) for engine in ENGINES]
        print(f"{request} | {b.spread(times[0])} | {b.spread(times[1])} | {statistics.median(times[1]) / statistics.median(times[0]):.2f} | {sizes[0]:.1f} | {sizes[1]:.1f}")


def memory(program: Path) -> None:
    print("request | search | transitions | most pending | most waiting | bindings or nodes, item by item | live MB, sampled | collections in that run | resident MiB, default flags")
    for w, demand in PLAN:
        for engine, name in ENGINES.items():
            request, want = w.text(engine, demand, 1, ALL), expected(w, demand)
            resident, _ = b.peak(program, request, want)
            _, seen = b.peak(program, request, want, *b.FINE)
            counts = ["-"] * 4
            if demand == "v":           # one run of these takes longer than the limit allows, to count all nodes after each transition
                sample = f.run(program, w.text(engine, "k", 1, 1))
                counts = sample.output.split() if sample else ["stopped"] * 4
            print(f"{request[1:]} | {name} | {' | '.join(counts)} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']} | {resident:.1f}", flush=True)


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" | "fault"]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `fault`, `table <raw.csv>`, or `measure <samples, at least 7> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca17d"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        if sys.argv[1] == "fault":
            fault(root)
            return
        program = build(root)
        if sys.argv[1] == "memory":
            memory(program)
            return
        check(program)
        if samples:
            measure(program, samples, raw)


if __name__ == "__main__":
    main()
