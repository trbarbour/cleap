#!/usr/bin/env python3
"""Step CA11F: the search in slices, compiled, compared with an account that shares no code with it, and measured
(doc/reports/REPORT-CA11F.md). Run by hand; the study's check covers agda/clients/CA11F and agda/test/refused/CA11F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11f/resume.py check'                       about two minutes, mostly compiling
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11f/resume.py measure <samples> <raw.csv>' the check, then the timings
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11f/resume.py support'                     what Program.agda reaches, as
                                                    executable support (doc/ARCHITECTURE.md, "Agda audit classes and strictness")

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run, and the answers of the shared workload, are step CA10F's own (agda/ca10f/run.py).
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
from collections.abc import Callable, Iterator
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


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What each transition must do, from a recursive walk. There is no frontier here: `beyond` is how many right sides the
# calls above have still to visit. The trees are written from the generated equations (agda/expected/generated.txt).

ID = tuple[bool, ...]
Answer = tuple[int, ...]


@dataclass(frozen=True)
class Choice:
    name: ID
    left: Callable[[], "Node"]
    right: Callable[[], "Node"]


Node = Choice | Answer | None                       # None: a failure


def draw(m: int, s: ID, then: Callable[[int], Node]) -> Node:
    """`upTo m` at the supply s, looked at by `then`."""
    return then(0) if m == 0 else Choice(s, lambda: then(m), lambda: draw(m - 1, (False, True, *s), then))


def left_deep(n: int, i: ID) -> Node:
    return (0,) if n == 0 else Choice(i, lambda: left_deep(n - 1, (False, *i)), lambda: (n,))


def barren(n: int, i: ID) -> Node:
    return None if n == 0 else Choice(i, lambda: None, lambda: barren(n - 1, (True, *i)))


def tree(member: str, n: int) -> Node:
    p, q = (False, False, False), (False, False, True, True, False)
    match member:
        case "u":
            return draw(n, (False,), lambda x: (x,))
        case "t":
            return draw(n, p, lambda x: draw(n, p, lambda bound: draw(bound, q, lambda y: (x, y))))
        case "b":
            return left_deep(n, ())
        case "e":
            return barren(n, ())
    fail(f"no tree for {member}")


@dataclass(frozen=True)
class Moment:
    """After one transition: the answer it gave, whether it met a cut, and how much is pending."""
    answer: Answer | None
    cut: bool
    pending: int


def walk(node: Node, fuel: int, past: dict[ID, bool], beyond: int) -> Iterator[Moment]:
    match node:
        case None:
            yield Moment(None, False, beyond)
        case Choice(name, left, right):
            if name in past:
                yield Moment(None, False, beyond + 1)
                yield from walk((right if past[name] else left)(), fuel, past, beyond)
            elif fuel == 0:
                yield Moment(None, True, beyond)
            else:
                yield Moment(None, False, beyond + 2)
                yield from walk(left(), fuel - 1, past | {name: False}, beyond + 1)
                yield from walk(right(), fuel - 1, past | {name: True}, beyond)
        case answer:
            yield Moment(answer, False, beyond)


def shown(a: Answer) -> str:
    return str(a[0]) if len(a) == 1 else f"({a[0]},{a[1]})"


def account(member: str, n: int, fuel: int, quota: int) -> dict[str, str]:
    """What the machine prints for each demand."""
    moments = list(walk(tree(member, n), fuel, {}, 0))
    slices = [moments[k:k + quota] for k in range(0, len(moments), quota)]
    status = "cut" if any(m.cut for m in moments) else "exhausted"
    answers = [m.answer for m in moments if m.answer is not None]
    lines = [" ".join([*(shown(m.answer) for m in part if m.answer is not None),
                       "paused" if k + 1 < len(slices) else status, str(part[-1].pending)]) for k, part in enumerate(slices)]
    totals = f.totals(status, answers)
    return {"t": "; ".join(lines) + "\n", "v": totals, "c": totals, "1": (shown(answers[0]) if answers else "none") + "\n",
            "p": f"{len(slices)} {max([0, *(part[-1].pending for part in slices[:-1])])}\n"}


def expected(member: str, n: int, fuel: int, demand: str) -> str:
    """For the sizes that are measured: the demands v, c and 1, from the inequalities of step CA10F or a formula."""
    match member:
        case "b":                    # n has price 1, n - 1 has 2, ..., and 1 and 0 both have n
            found = [(x,) for x in range(n + 1) if (n - x + 1 if x else n) <= fuel]
            status = "exhausted" if fuel >= n else "cut"
        case "e":
            found, status = [], "exhausted" if fuel >= n else "cut"
        case "d":
            status, found = f.predicted("u", 3, fuel)
        case _:
            status, found = f.predicted(member, n, fuel)
    if demand == "1":
        return (shown(found[0]) if found else "none") + "\n"
    return f.totals(status, found)


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca11f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def prints(program: Path, request: str, want: str) -> None:
    sample = f.run(program, request)
    if sample is None:
        fail(f"'{request}' was stopped by a limit")
    if sample.output != want:
        fail(f"'{request}' prints {sample.output[:300]!r}; expected {want[:300]!r}")


def check(program: Path) -> None:
    lines = [line.split("|") for line in (HERE / "ca11f" / "pauses.txt").read_text().splitlines() if not line.startswith("#")]
    if not lines:
        fail("pauses.txt is empty")
    work = [(request.strip(), want.strip() + "\n") for request, want in lines]
    by_hand = len(work)
    for member, sizes in (("u", (0, 1, 2, 5)), ("t", (0, 1, 2, 3)), ("b", (0, 1, 2, 5)), ("e", (0, 1, 2, 5))):
        for n in sizes:
            for fuel in {0, 1, n, n + 1}:
                length = len(list(walk(tree(member, n), fuel, {}, 0)))
                for quota in sorted({1, 2, 3, 7, max(1, length - 1), length, length + 1}):
                    work += [(f"m{member}{demand} {n} {fuel} {quota}", want) for demand, want in account(member, n, fuel, quota).items()]
                for engine in "sw":
                    work += [(f"{engine}{member}{demand} {n} {fuel} 0", account(member, n, fuel, 1)[demand]) for demand in "v1"]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda item: prints(program, *item), work))
    print(f"check: {by_hand} requests written by hand and {len(work) - by_hand} others printed what was expected", flush=True)
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA11F").glob("*.hs"))
    if own != ["Machine"] or any((code / m).exists() for m in ("Cubical", "Translated.hs", "Link/Correct.hs")):
        fail(f"other modules are compiled: {own}")
    print("compiled: of this step's modules CA11F.Machine alone, and no proof")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

# An engine, the demand and the quota: the search with either `join`, and the machine in one slice and in shorter ones.
WHOLE: Final = 10 ** 9
WAYS: Final = {"search, strict join": ("s", "v", 0), "search, waiting join": ("w", "v", 0), "machine, one run": ("m", "v", WHOLE),
               "slices of 1000": ("m", "v", 1000), "slices of 100": ("m", "v", 100), "slices of 10": ("m", "v", 10),
               "slices of 1": ("m", "v", 1), "slices of 100, answers taken out": ("m", "c", 100),
               "slices of 1, answers taken out": ("m", "c", 1)}
FIRST: Final = {"first answer, strict join": ("s", "1", 0), "first answer, waiting join": ("w", "1", 0), "first answer, slices of 10": ("m", "1", 10)}
SIZES: Final = [("t", 128, 129), ("t", 128, 64), ("u", 600, 600), ("i", 16, 48), ("i", 32, 96), ("d", 100000, 3), ("b", 300, 300), ("e", 300, 300)]
FIRSTS: Final = [("t", 128, 129), ("u", 600, 600), ("e", 300, 300)]

Key = tuple[str, tuple[str, int, int]]


def request(key: Key) -> str:
    engine, demand, quota = (WAYS | FIRST)[key[0]]
    member, n, fuel = key[1]
    return f"{engine}{member}{demand} {n} {fuel} {quota}"


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.1f} ({min(values):.1f}-{max(values):.1f})"


def measure(program: Path, samples: int, raw: Path) -> None:
    keys: list[Key] = [(way, size) for size in SIZES for way in WAYS] + [(way, size) for size in FIRSTS for way in FIRST]
    want = {key: expected(*key[1], (WAYS | FIRST)[key[0]][1]) for key in keys}
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; one warm-up, then {samples} rounds; "
          f"limits {f.TIME_LIMIT:.0f} s and heap {f.MEMORY_LIMIT}")
    for member, n, fuel in SIZES:
        sample = f.run(program, f"m{member}p {n} {fuel} 1")
        if sample is None:
            fail("counting the transitions was stopped by a limit")
        transitions, most = sample.output.split()
        print(f"{member} {n} {fuel}: {transitions} transitions, at most {most} items pending")
    taken: dict[Key, list[f.Sample]] = {key: [] for key in keys}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "way", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):             # the first round is a warm-up
            shifted = keys[turn * 7 % len(keys):] + keys[:turn * 7 % len(keys)]
            for key in shifted if turn % 2 else reversed(shifted):
                sample = f.run(program, request(key))
                if sample is None:
                    fail(f"'{request(key)}' was stopped by a limit")
                if sample.output != want[key]:
                    fail(f"'{request(key)}' prints {sample.output[:200]!r}; expected {want[key]!r}")
                if turn:
                    taken[key].append(sample)
                    table.writerow([turn, key[0], request(key), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print("request | way | elapsed ms: median (range) | cpu ms: median (range) | allocated MB | peak live MB, an untimed run")
    for key, runs in taken.items():
        seen = f.run(program, request(key), f.OFTEN)
        print(f"{key[1][0]} {key[1][1]} {key[1][2]} | {key[0]} | {spread([1000 * s.elapsed for s in runs])} | {spread([1000 * s.cpu for s in runs])} | "
              f"{statistics.median(s.allocated for s in runs):.2f} | {f'{seen.live:.2f}' if seen else 'censored'}")


# ---------------------------------------------------------------------------------------------------------------------
# The measured program as executable support. CAF2's checker is for the core, and refuses it; this is a review of its imports.

SUPPORT: Final = {"Program", "CA10F.Program", "CA10J.Program"}     # every other project module that it reaches is core
STRICT: Final = "Agda.Builtin.Strict"


def core_builtins() -> set[str]:
    text = (HERE / "caf2" / "src" / "Roots.hs").read_text()
    listed = text.split("allowedBuiltins = ", 1)[1].split("]", 1)[0]
    names = {"Agda.Primitive", *("Agda.Builtin." + name for name in re.findall(r'"([A-Z][A-Za-z]*)"', listed))}
    if "Agda.Builtin.Nat" not in names or STRICT in names:
        fail(f"CAF2's list of builtins isn't read correctly: {sorted(names)}")
    return names


def support(root: Path) -> None:
    allowed = core_builtins()
    done = subprocess.run(["agda", f"--dependency-graph={root / 'graph.dot'}", "Program.agda"], cwd=root / "ca11f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"Program is not accepted: {done.stdout[-3000:]}{done.stderr}")
    graph = (root / "graph.dot").read_text()
    # Agda leaves out an edge that a longer path implies. So a path from a core module to a forbidden one is still there, and
    # one of its edges leaves the core. What a support module imports itself is read from its text.
    names = dict(re.findall(r'(m\d+)\[label="([^"]*)"', graph))
    edges = {(names[a], names[b]) for a, b in re.findall(r"(m\d+) -> (m\d+)", graph)}
    if "Program" not in names.values() or not edges:
        fail("the graph doesn't show Program")
    ours = sorted(name for name in names.values() if not name.startswith("Agda."))
    for module in ours:
        files = [file for part in ("src", "clients", "ca11f") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
        if len(files) != 1:
            fail(f"{module} is {len(files)} files")
        options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
        if options != ["{-# OPTIONS --safe --cubical-compatible #-}"]:
            fail(f"{module} has the options {options}")
    for importer, module in sorted(edges):
        if module in SUPPORT and importer not in SUPPORT:
            fail(f"{importer} is core and imports {module}, which is support")
        if module.startswith("Agda.") and not importer.startswith("Agda.") and module not in allowed and not (module == STRICT and importer in SUPPORT):
            fail(f"{importer} imports {module}")
    for module in sorted(SUPPORT):
        text = next(file for part in ("clients", "ca11f") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()).read_text()
        print(f"support {module}: imports {' '.join(sorted(set(re.findall(r'^ *(?:open +)?import +([^ \n]+)', text, re.M))))}")
    print(f"core, reached from it: {' '.join(m for m in ours if m not in SUPPORT)}")


def main() -> None:
    match sys.argv[1:]:
        case ["check"] | ["support"]:
            samples, raw = 0, Path()
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check` or `support`, or `measure` with <samples, at least 5> <raw.csv>")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca11f"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        if sys.argv[1] == "support":
            support(root)
            return
        program = build(root)
        check(program)
        if samples:
            measure(program, samples, raw)


if __name__ == "__main__":
    main()
