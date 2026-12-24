#!/usr/bin/env python3
"""Step CA11C: the three stores compiled in one program, compared with accounts that share no code with them, and measured
(doc/reports/REPORT-CA11C.md). Run by hand; the study's check covers agda/clients/CA11C and agda/test/refused/CA11C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py check'                 answers, status and counts; 2 minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py memory'                greatest live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py fault'                 two faults put in; the answers must show them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py counts'                counts of the measured sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py profile'               calls of `meet` that GHC sees, beside
                                                                                         the count

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run, its limits (60 s, 4 GB) and the answers of the shared workload are step CA10F's (agda/ca10f/run.py).
"""
import csv
import importlib.util
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

STORES: Final = {"l": "list", "t": "trie", "c": "compressed"}
JOINS: Final = {"s": "strict", "w": "waiting"}
ENGINES: Final = [s + j for j in JOINS for s in STORES]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11c: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed. All answers come from CA10F's inequalities, which know of no search.

def answers(member: str, k: int, n: int, fuel: int) -> tuple[str, list[tuple[int, ...]]]:
    match member:
        case "u" | "c" | "o" | "f":
            return f.predicted("u", k, fuel)
        case "t":
            return f.predicted("t", k, fuel)
        case "p":
            return f.predicted("s", k, fuel)
        case "m":
            status, found = f.predicted("u", k, fuel)
            return status if n else "exhausted", [(b + x,) for b in range(n, 0, -1) for x, in found]
    fail(f"no member {member}")


def expected(request: str) -> str:
    """`request` without its engine."""
    letters, k, n, fuel = request.split()
    status, found = answers(letters[0], int(k), int(n), int(fuel))
    if letters[1] == "1":
        return f.rendered("", found[:1]).strip() + "\n" if found else "none\n"
    return f.rendered(status, found) if letters[1] == "r" else f.totals(status, found)


def enough(member: str, k: int) -> int:
    return f.enough({"t": "t", "p": "s"}.get(member, "u"), k)


# ---------------------------------------------------------------------------------------------------------------------
# The counts of CA11C.Count, from the set of keys alone. No trie is built: a compressed trie has its nodes at the keys and
# at the points where two of them part, so what a key meets there follows from common prefixes.

ID = str


@dataclass(frozen=True)
class Choice:
    name: ID
    left: Callable[[], "Node"]
    right: Callable[[], "Node"]


Node = Choice | None                # None: an answer


def draw(m: int, s: ID, then: Callable[[int], Node]) -> Node:
    """`upTo m` at the supply s, looked at by `then`."""
    return then(0) if m == 0 else Choice(s, lambda: then(m), lambda: draw(m - 1, "01" + s, then))


def chain(k: int, word: Callable[[int], ID]) -> Node:
    def go(d: int) -> Node:
        return None if d == k else Choice(word(d), lambda: None, lambda: go(d + 1))
    return go(0)


def tree(member: str, k: int, n: int) -> Node:
    under = "01" * n + "0"          # the supply after n calls
    match member:
        case "u":
            return draw(k, "0", lambda x: None)
        case "t":
            return draw(k, "000", lambda x: draw(k, "000", lambda bound: draw(bound, "00110", lambda y: None)))
        case "c" | "o":
            return draw(k, "01" + under, lambda x: None)
        case "p":
            return draw(k, "00" + under, lambda x: draw(x, "01" + under, lambda y: None))
        case "f":
            return chain(k, lambda d: "0" * n + "1" * d + "0")
    fail(f"no tree for {member}")


def common(i: ID, j: ID) -> int:
    return len(os.path.commonprefix((i, j)))


def update(i: ID, keys: list[ID]) -> tuple[int, int, int, int]:
    """Calls of `meet`, splits, bits copied for them, nodes made."""
    if not keys:
        return 0, 0, 0, 1
    nodes = {a[:common(a, b)] for a in keys for b in keys}
    above = [len(w) for w in nodes if w != i and i.startswith(w)]
    deepest = max(common(i, key) for key in keys)
    if i in nodes:
        return deepest + 1, 0, 0, len(above) + 1
    if deepest == len(i):                               # inside a label
        return deepest + 1, 1, 0, len(above) + 2
    if i[:deepest] in nodes:                            # beyond a node that has nothing on that side
        return deepest + 1, 0, 0, len(above) + 1
    return deepest + 1, 1, deepest - max((w + 1 for w in above), default=0), len(above) + 3


def counts(node: Node, fuel: int, past: tuple[tuple[ID, bool], ...] = ()) -> list[int]:
    if node is None:
        return [0] * 9
    keys = [name for name, _ in past]
    overlaps = [common(node.name, key) for key in keys]
    hit = next((k for k, key in enumerate(keys) if key == node.name), None)
    scanned = overlaps if hit is None else overlaps[:hit + 1]
    deepest = max(overlaps, default=-1)
    visited = deepest + 1 + (0 if deepest == len(node.name) else 1)
    here = [1, sum(scanned) + len(scanned), visited, 0, deepest + 1, 0, 0, 0, 0]
    below: list[tuple[Node, tuple[tuple[ID, bool], ...]]] = []
    if hit is not None:
        below = [(node.right() if past[hit][1] else node.left(), past)]
    elif fuel > 0:
        fuel -= 1
        for side, way in ((node.left(), False), (node.right(), True)):
            below.append((side, ((node.name, way), *past)))
            if side is not None:                        # only then is the update looked at
                here = [a + b for a, b in zip(here, [0, 0, 0, len(node.name) + 1, 0, *update(node.name, keys)])]
    return [sum(column) for column in zip(here, *(counts(side, fuel, now) for side, now in below))]


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca11c", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def prints(program: Path, request: str, want: str) -> None:
    sample = f.run(program, request)
    if sample is None:
        fail(f"'{request}' was stopped by a limit")
    if sample.output != want:
        fail(f"'{request}' prints {sample.output[:200]!r}; expected {want[:200]!r}")


# Written by hand from the meaning of the requests, not from a run.
BY_HAND: Final = {
    "ur 0 0 0": "exhausted 0", "ur 1 0 0": "cut", "ur 3 0 2": "cut 3 2", "cr 2 1 2": "exhausted 2 1 0", "cr 2 1 1": "cut 2",
    "pr 1 1 2": "exhausted 1 0 0", "pr 1 1 1": "cut 0", "tr 1 0 2": "exhausted (1,1) (1,0) (0,0)", "fr 2 3 1": "cut 2",
    "or 2 3 9": "exhausted 2 1 0", "mv 1 2 1": "exhausted 4 8", "mv 1 2 0": "cut 0 0", "c1 3 5 3": "3", "c1 3 5 0": "none",
    "xr 1 1 1": "not a request", "ur 1 1": "not a request", "mr 1 1 1": "not a request"}
COUNTED: Final = (
    [("u", k, 0, k) for k in (0, 1, 2, 9, 40)] + [("u", 40, 0, 20)] + [("t", k, 0, k + 1) for k in (0, 1, 2, 5, 12)] + [("t", 12, 0, 6)]
    + [(m, k, n, enough(m, k)) for m in "copf" for k in (0, 1, 2, 5) for n in (0, 1, 7)] + [("p", 9, 30, 5)])


def check(program: Path) -> None:
    work = [(engine + request, want + "\n") for request, want in BY_HAND.items() for engine in ENGINES]
    cases = [(m, k, n, fuel) for m in "utcpof" for k in range(6) for n in ((0,) if m in "ut" else (0, 1, 6)) for fuel in range(enough(m, k) + 2)]
    work += [(f"{engine}{m}{demand} {k} {n} {fuel}", expected(f"{m}{demand} {k} {n} {fuel}"))
             for m, k, n, fuel in cases for demand in "rv1" for engine in ENGINES]
    work += [(f"{engine}mv {k} {n} {fuel}", expected(f"mv {k} {n} {fuel}")) for k in range(4) for n in (0, 1, 5) for fuel in range(k + 2) for engine in ENGINES]
    work += [(f"ls{m}c {k} {n} {fuel}", " ".join(map(str, counts(tree(m, k, n), fuel))) + "\n") for m, k, n, fuel in COUNTED]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda item: prints(program, *item), work))
    print(f"check: {len(work)} runs printed what was expected: {len(BY_HAND)} requests written by hand and {len(cases)} cases of the "
          f"inequalities, on {len(ENGINES)} searches; {len(COUNTED)} counts")
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA11C").glob("*.hs"))
    if own != ["Compressed", "Count", "Deep", "Workloads"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: {len(list(code.rglob('*.hs')))} modules, of this step {', '.join(own)}, and no proof", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

FAR: Final = 100000
BOTH_JOINS: Final = [
    "uv 0 0 0", "uv 600 0 600", "uv 1500 0 1500", "uv 1500 0 750", "u1 1500 0 1500", "ur 1500 0 1500",
    "tv 32 0 33", "tv 128 0 64", "tv 128 0 129", "tr 128 0 129",
    "cv 3 1000 3", "cv 3 10000 3", f"cv 3 {FAR} 3", f"cv 64 {FAR} 64"]
# One join is enough where only the store is in question: the runtime's.
STRICT: Final = [
    *(f"cv {k} {FAR} {k}" for k in (0, 1, 2, 4, 5, 6, 8, 16, 32)), *(f"cv {k} 1000 {k}" for k in (16, 64, 256)),
    *(f"pv {k} {FAR} {k + 1}" for k in (1, 2, 4, 8, 16)),
    *(f"{m}v {k} {FAR} {k}" for m in "of" for k in (1, 2, 3, 4, 8, 32)),
    *(f"mv {k} 50000 {k}" for k in (0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32))]
PLAN: Final = [(r, ENGINES) for r in BOTH_JOINS] + [(r, [s + "s" for s in STORES]) for r in STRICT]


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.1f} ({min(values):.1f}-{max(values):.1f})"


def measure(program: Path, samples: int, raw: Path) -> None:
    for request, engines in PLAN:               # order and status first, on every store
        rendered = request if request.startswith("m") else request[0] + "r" + request[2:]
        want = expected(rendered)
        for engine in engines:
            prints(program, engine + rendered, want)
    print(f"validated: ordered answers and status of {len(PLAN)} requests; for the {sum(r.startswith('m') for r, _ in PLAN)} with many "
          "searches, status, number and sum")
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    revision = subprocess.run(["git", "-C", str(HERE), "describe", "--always", "--dirty"], capture_output=True, text=True).stdout.strip()
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; revision {revision}")
    print(f"limits: {f.TIME_LIMIT:.0f} s, heap {f.MEMORY_LIMIT}; GHC flags: Agda's own and -rtsopts; one warm-up, then {samples} rounds", flush=True)
    want_of = {request: expected(request) for request, _ in PLAN}
    taken: dict[tuple[str, str], list[f.Sample]] = {(r, e): [] for r, engines in PLAN for e in engines}
    stopped: dict[tuple[str, str], int] = {}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "engine", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):         # the first round is a warm-up
            for request, engines in PLAN if turn % 2 else reversed(PLAN):
                first = turn % len(engines)
                for engine in engines[first:] + engines[:first]:
                    sample = f.run(program, f"{engine}{request}")
                    if sample is not None and sample.output != want_of[request]:
                        fail(f"'{engine}{request}' prints {sample.output[:200]!r}")
                    if not turn:
                        continue
                    if sample is None:
                        stopped[request, engine] = stopped.get((request, engine), 0) + 1
                        table.writerow([turn, engine, request, "censored", "", "", ""])
                        continue
                    taken[request, engine].append(sample)
                    table.writerow([turn, engine, request, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    table_of(raw)


def table_of(raw: Path) -> None:
    """The summary, from the raw samples alone."""
    with raw.open() as file:
        rows = list(csv.DictReader(file))
    groups: dict[tuple[str, str], list[dict[str, str]]] = {}
    for row in rows:
        groups.setdefault((row["request"], row["engine"]), []).append(row)
    print("request | store | join | elapsed ms: median (range) | cpu ms: median (range) | allocated MB")
    for request, engines in PLAN:
        for engine in engines:
            runs = groups[request, engine]
            label = f"{request} | {STORES[engine[0]]} | {JOINS[engine[1]]}"
            stopped = sum(run["elapsed s"] == "censored" for run in runs)
            if stopped:
                print(f"{label} | censored in {stopped} of {len(runs)}")
                continue
            elapsed, cpu = ([1000 * float(run[key]) for run in runs] for key in ("elapsed s", "cpu s"))
            print(f"{label} | {spread(elapsed)} | {spread(cpu)} | {statistics.median(float(run['allocated MB']) for run in runs):.2f}")


# CA10F's options collect again only when live memory has doubled, so the greatest amount can be missed by up to a half.
# With the last one a collection follows every 64 KB. Such runs are slow, and aren't timed.
FINE: Final = (*f.OFTEN, "-F0.1")
HELD: Final = ["uv 600 0 600", "tv 128 0 129", f"cv 3 {FAR} 3", f"cv 32 {FAR} 32", f"pv 8 {FAR} 9", f"ov 8 {FAR} 8", f"ov 32 {FAR} 32",
               f"fv 8 {FAR} 8", f"fv 32 {FAR} 32"]


def memory(program: Path) -> None:
    print("request | join | greatest live MB: list | trie | compressed")
    for request in HELD:
        for join in JOINS:
            seen = [f.run(program, store + join + request, FINE) for store in STORES]
            for sample in seen:
                if sample is not None and sample.output != expected(request):
                    fail(f"'{request}' prints {sample.output[:200]!r}")
            print(f"{request} | {JOINS[join]} | " + " | ".join(f"{x.live:.2f}" if x else "censored" for x in seen), flush=True)


def fault(root: Path) -> None:
    """The answers must show both faults. CA10F's triangle shows the first alone; the second needs a shorter identity after a
    longer one that it begins, as in `pairs k 0`."""
    file = root / "clients" / "CA11C" / "Compressed.agda"
    text = file.read_text()
    cases = [f"{m}r {k} {n} {fuel}" for m in "utcpof" for k in range(5) for n in ((0,) if m in "ut" else (0, 3)) for fuel in range(enough(m, k) + 2)]
    for name, old, new in (
            ("a split forgets the common bits", "fork (common w i) b", "fork [] b"),
            ("a key inside a label is taken for its node", "atM (inside _ _)     m l r = nothing", "atM (inside _ _)     m l r = m")):
        if text.count(old) != 1:
            fail(f"the fault was not put in: {old!r}")
        file.write_text(text.replace(old, new))
        program = build(root)
        with ThreadPoolExecutor(4) as pool:
            printed = list(pool.map(lambda request: f.run(program, "cs" + request), cases))
        wrong = [request for request, sample in zip(cases, printed) if sample is None or sample.output != expected(request)]
        if not wrong:
            fail(f"{name}: no request shows it")
        print(f"{name}: {len(wrong)} of {len(cases)} requests are answered wrongly, "
              f"the first is {wrong[0]!r}", flush=True)


SIZES: Final = ["u 600 0 600", "t 64 0 65", "t 128 0 129", "c 3 1000 3", "c 3 10000 3", "c 3 100000 3", "c 64 1000 64", "p 8 1000 9", "f 8 1000 8"]


def show_counts(program: Path) -> None:
    print("request | lookups | list: calls of sameID | trie: visited, copied | compressed: calls of meet in lookups, in updates; splits; bits copied; nodes made")
    for request in SIZES:
        sample = f.run(program, f"ls{request[0]}c{request[1:]}")
        if sample is None:
            print(f"{request} | stopped by a limit")
            continue
        a, b, c, d, e, g, h, i, j = map(int, sample.output.split())
        print(f"{request} | {a} | {b} | {c}, {d} | {e}, {g}; {h}; {i}; {j}")


def profile(program: Path) -> None:
    """The lookups are all needed. An update is needed as far as a later lookup goes, so the count is a bound for it."""
    for request in ("u 200 0 200", "t 16 0 17", "c 8 1000 8", "p 4 1000 5", "f 8 1000 8", "o 8 1000 8"):
        subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=f"cs{request[0]}v{request[1:]}\n", text=True, cwd=program.parent, check=True,
                       stdout=subprocess.DEVNULL)
        text = (program.parent / "Main.prof").read_text()
        seen = {name: sum(int(line.split()[-5]) for line in text.splitlines() if re.match(rf"\s*d_{name}_\d+ ", line) and len(line.split()) > 7)
                for name in ("meet", "common")}
        sample = f.run(program, f"ls{request[0]}c{request[1:]}")
        if sample is None:
            fail(f"counting {request} was stopped")
        count = list(map(int, sample.output.split()))
        print(f"{request}: GHC sees {seen['meet']} calls of meet; the count is {count[4]} + {count[5]} = {count[4] + count[5]}. "
              f"common: {seen['common']} calls; {count[7]} bits and {count[6]} splits")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "counts" | "profile" | "memory" | "fault"]:
            samples, raw = 0, Path()
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `counts`, `profile`, `memory`, `fault`, `table` with <raw.csv>, or `measure` with <samples, at least 7> <raw.csv>")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca11c"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        if sys.argv[1] == "profile":
            profile(build(root, "-prof", "-fprof-auto-top"))
            return
        if sys.argv[1] == "fault":
            fault(root)
            return
        program = build(root)
        if sys.argv[1] == "memory":
            memory(program)
            return
        if sys.argv[1] == "counts":
            show_counts(program)
            return
        check(program)
        if samples:
            measure(program, samples, raw)


if __name__ == "__main__":
    main()
