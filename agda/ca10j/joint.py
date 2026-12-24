#!/usr/bin/env python3
"""Step CA10J: the joined searches compiled, compared with accounts that share no code with them, and measured
(doc/reports/REPORT-CA10J.md). Run by hand; the study's check covers agda/clients/CA10J and agda/test/refused/CA10J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py check'                       about a minute
    nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py measure <samples> <raw.csv>' the check, then a minute a sample
    nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py printed <samples> <raw.csv>' the same for CA8's client, which
                                                                                                asks for the status first
    nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py profile'                     where the time goes, by GHC
    nix-shell agda/toolchain.nix --run 'python3 agda/ca10j/joint.py trial'                       the runtime's own `join` made to
                                                                wait, on a copy: every core module again, then the check; 4 minutes

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
answers of the shared workload, and how a program is run, are step CA10F's own (agda/ca10f/run.py).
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
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

ENGINES: Final = {"ls": "list, strict", "lw": "list, waiting", "ts": "trie, strict", "tw": "trie, waiting"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca10j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

def answers(member: str, n: int, fuel: int) -> tuple[str, list[tuple[int, ...]]]:
    if member in "gp":              # chains with the words of `upTo n`
        return f.predicted("u", n, fuel)
    if member == "d":               # `upTo 3`, whatever n is
        return f.predicted("u", 3, fuel)
    return f.predicted(member, n, fuel)


def expected(request: str) -> str:
    """`request` without its engine: <member><demand> <n> <fuel>."""
    letters, n, fuel = request.split()
    status, found = answers(letters[0], int(n), int(fuel))
    if letters[1] == "1":
        return f.rendered("", found[:1]).strip() + "\n" if found else "none\n"
    return f.rendered(status, found) if letters[1] == "r" else f.totals(status, found)


# ---------------------------------------------------------------------------------------------------------------------
# The steps of the two stores, on trees written here from the generated equations (agda/expected/generated.txt)

ID = tuple[bool, ...]


@dataclass(frozen=True)
class Choice:
    name: ID
    left: Callable[[], "Node"]
    right: Callable[[], "Node"]


Node = Choice | None                # None: an answer


def draw(m: int, s: ID, then: Callable[[int], Node]) -> Node:
    """`upTo m` at the supply s, looked at by `then`."""
    return then(0) if m == 0 else Choice(s, lambda: then(m), lambda: draw(m - 1, (False, True, *s), then))


def tree(member: str, n: int) -> Node:
    if member == "u":
        return draw(n, (False,), lambda x: None)
    p, q = (False, False, False), (False, False, True, True, False)
    return draw(n, p, lambda x: draw(n, p, lambda bound: draw(bound, q, lambda y: None)))


def common(i: ID, j: ID) -> int:
    k = 0
    while k < len(i) and k < len(j) and i[k] == j[k]:
        k += 1
    return k


def steps(node: Node, fuel: int, past: tuple[tuple[ID, bool], ...] = ()) -> list[int]:
    """Lookups, bindings compared, calls of `sameID`, nodes and leaves visited in the trie, nodes copied by `put`."""
    if node is None:
        return [0] * 5
    overlaps = [common(node.name, name) for name, _ in past]
    hit = next((k for k, (name, _) in enumerate(past) if name == node.name), None)
    scanned = overlaps if hit is None else overlaps[:hit + 1]
    deepest = max(overlaps, default=-1)         # the trie's nodes are the beginnings of its keys
    visited = deepest + 1 + (0 if deepest == len(node.name) else 1)
    here = [1, len(scanned), sum(scanned) + len(scanned), visited, 0]
    if hit is not None:
        below = [steps(node.right() if past[hit][1] else node.left(), fuel, past)]
    elif fuel == 0:
        below = []
    else:
        here[4] = 2 * (len(node.name) + 1)
        below = [steps(side(), fuel - 1, ((node.name, way), *past)) for side, way in ((node.left, False), (node.right, True))]
    return [sum(column) for column in zip(here, *below)]


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, main: str, out: str, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / out}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), f"{main}.agda"]
    done = subprocess.run(command, cwd=root / "ca10j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{main} is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / out / main


def prints(program: Path, request: str, want: str) -> None:
    sample = f.run(program, request)
    if sample is None:
        fail(f"'{request}' was stopped by a limit")
    if sample.output != want:
        fail(f"'{request}' prints {sample.output[:200]!r}; expected {want[:200]!r}")


def written(file: Path) -> list[list[str]]:
    lines = [[part.strip() for part in line.split("|")] for line in file.read_text().splitlines() if not line.startswith("#")]
    if not lines:
        fail(f"{file} is empty")
    return lines


def check(program: Path) -> None:
    work: list[tuple[str, str]] = []
    vectors = written(HERE / "ca10f" / "vectors.txt")
    for request, want in vectors:
        member, demand, rest = request.split(" ", 2)
        work += [(f"{engine}{member}{demand} {rest}", want + "\n") for engine in ENGINES]
    cases = [(member, n, fuel) for member in f.NAMES for n in range(6) for fuel in range(f.enough(member, n) + 2)]
    cases += [(member, n, fuel) for member in "gp" for n in (0, 1, 5, 40) for fuel in (0, n // 2, n, n + 1)]
    cases += [("d", n, fuel) for n in (0, 1, 50) for fuel in range(5)]
    for member, n, fuel in cases:
        for demand in "rv1":
            request = f"{member}{demand} {n} {fuel}"
            work += [(engine + request, expected(request)) for engine in ENGINES]
    counted = [("u", n, fuel) for n, fuel in ((0, 0), (1, 1), (9, 9), (40, 40), (40, 20))]
    counted += [("t", n, fuel) for n, fuel in ((0, 0), (1, 2), (2, 2), (5, 6), (16, 17), (16, 8), (32, 33))]
    work += [(f"ls{m}c {n} {fuel}", " ".join(map(str, steps(tree(m, n), fuel))) + "\n") for m, n, fuel in counted]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda item: prints(program, *item), work))
    print(f"check: {len(work)} runs printed what was expected: {len(vectors)} requests written by hand and {len(cases)} cases "
          f"of the inequalities on {len(ENGINES)} searches, and {len(counted)} counts of steps")
    code = program.parent / "MAlonzo" / "Code"
    proofs = [m for m in ("CA10J/Agreement", "CA10J/RightFirst", "CA10J/Progress", "CA10F/Linked", "CA10F/Closed", "Translated", "Cubical") if
              (code / m).exists() or (code / f"{m}.hs").exists()]
    if proofs:
        fail(f"proofs are compiled into the measured program: {proofs}")


def check_places(program: Path) -> None:
    by_hand = written(HERE / "ca10j" / "places.txt")
    for request, *want in by_hand:
        prints(program, request, "\n".join(want) + "\n")
    done = 0
    for member in "uti":
        for n in range(4):
            every = f.priced(member, n)
            enough = f.enough(member, n)
            for fuel in range(enough + 2):
                for extra in (0, 1, enough):
                    status, left = f.predicted(member, n, fuel)
                    other, right = f.predicted(member, n, fuel + extra)
                    # An occurrence is its number in the full list, so equal answers are told apart. Reversed, it counts from the end.
                    places = [len(every) - 1 - k for k, (_, cost) in enumerate(every) if cost <= fuel]
                    says = " ".join(["at", *map(str, places)]) if other == "exhausted" else "no places: the second is cut"
                    prints(program, f"{member} {n} {fuel} {extra}", f.rendered(status, left) + f.rendered(other, right[::-1]) + says + "\n")
                    done += 1
    print(f"places: {len(by_hand)} requests written by hand and {done} others gave each occurrence its own place in the other search")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

SIZES: Final = (0, 1, 100, 300, 600, 900, 1200, 1500)
REQUESTS: Final = [
    *(f"uv {n} {n}" for n in SIZES), "uv 1500 750", "uv 1500 3000",
    *(f"tv {n} {n + 1}" for n in (8, 16, 32, 64, 128)), "tv 128 0", "tv 128 64", "tv 128 258",
    *(f"{m}v 128 {f.enough(m, 128)}" for m in "fsm"), "iv 8 24", "iv 16 48",
    "dv 1000 3", "dv 10000 3", "dv 100000 3", "gv 900 900", "pv 900 900",
    "u1 1500 1500", "u1 1500 750", "t1 128 129", "i1 16 48", "tr 128 129"]
PRINTED: Final = ["tr 64 65", "tr 128 129", "sr 128 129", "ur 900 900", "ur 1500 1500"]


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.1f} ({min(values):.1f}-{max(values):.1f})"


def measure(program: Path, requests: list[str], samples: int, raw: Path) -> None:
    want = {request: expected(request) for request in requests}
    taken: dict[tuple[str, str], list[f.Sample]] = {(r, e): [] for r in requests for e in ENGINES}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "engine", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):             # the first round is a warm-up
            for request in requests if turn % 2 else reversed(requests):
                for engine in list(ENGINES)[turn % 4:] + list(ENGINES)[:turn % 4]:
                    sample = f.run(program, engine + request)
                    if sample is None:
                        fail(f"'{engine}{request}' was stopped by a limit")
                    if sample.output != want[request]:
                        fail(f"'{engine}{request}' prints {sample.output[:200]!r}")
                    if turn:
                        taken[request, engine].append(sample)
                        table.writerow([turn, engine, request, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    live = {key: f.run(program, key[1] + key[0], f.OFTEN) for key in taken if key[0] not in ("uv 1200 1200", "uv 1500 3000")}
    print("request | search | elapsed ms: median (range) | cpu ms: median (range) | allocated MB | peak live MB, an untimed run (-: not run, or stopped)")
    for (request, engine), runs in taken.items():
        seen = live.get((request, engine))
        print(f"{request} | {ENGINES[engine]} | {spread([1000 * s.elapsed for s in runs])} | {spread([1000 * s.cpu for s in runs])} | "
              f"{statistics.median(s.allocated for s in runs):.2f} | {f'{seen.live:.2f}' if seen else '-'}")


def profile(program: Path) -> None:
    for request in ("lsuv 600 600", "tsuv 600 600", "lstv 128 129", "tstv 128 129", "lsiv 16 48"):
        subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", text=True, cwd=program.parent, check=True, stdout=subprocess.DEVNULL)
        rows = (program.parent / "Main.prof").read_text().split("COST CENTRE", 2)[1].splitlines()[1:]
        shares = [(row.split()[0], float(row.split()[-2]), float(row.split()[-1])) for row in rows if re.search(r"\d\.\d +\d+\.\d$", row)]
        print(f"{request}: " + "; ".join(f"{name} {time}% of time, {space}% of allocation" for name, time, space in shares[:7]))


def trial(root: Path) -> None:
    """One line of the shared runtime changed on the copy. What the pilot's core proves must be accepted as it stands."""
    runtime = root / "src" / "Kics" / "Runtime.agda"
    old = "join (outcome xs p) (outcome ys q) = outcome (xs ++ ys) (both p q)\n"
    new = "join a b = outcome (answers a ++ answers b) (both (status a) (status b))\n"
    text = runtime.read_text()
    if text.count(old) != 1:
        fail("the runtime's join isn't the one that the trial changes")
    before = f.run(build(root, "Main", "before"), "lsu1 1500 1500")
    runtime.write_text(text.replace(old, new))
    core = "{-# OPTIONS --safe --cubical-compatible #-}"
    modules = [str(file.relative_to(root / part).with_suffix("")).replace("/", ".") for part in ("src", "clients")
               for file in sorted((root / part).rglob("*.agda")) if file.read_text().splitlines()[0] == core]
    (root / "clients" / "Everything.agda").write_text(f"{core}\nmodule Everything where\n" + "".join(f"import {m}\n" for m in modules))
    shutil.copy(HERE / "cleap-agda.agda-lib", root)
    done = subprocess.run(["agda", "clients/Everything.agda"], cwd=root, capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"a module isn't accepted with the other join: {done.stdout[-3000:]}")
    print(f"trial: with a join that waits, all {len(modules)} modules in the core's mode are accepted as they stand", flush=True)
    program = build(root, "Main", "after")
    check(program)
    after = f.run(program, "lsu1 1500 1500")
    if before is None or after is None or before.output != after.output:
        fail("the first answer isn't the same before and after")
    print(f"trial: the first answer of upTo 1500 by the runtime's own search: {before.cpu:.3f} s before, {after.cpu:.3f} s after")


def main() -> None:
    match sys.argv[1:]:
        case ["check"] | ["profile"] | ["trial"]:
            samples, raw = 0, Path()
        case ["measure" | "printed", number, file] if number.isdigit() and int(number) >= 5:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `profile`, `trial`, or `measure` or `printed` with <samples, at least 5> <raw.csv>")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "test", "ca10j"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        if sys.argv[1] == "profile":
            profile(build(root, "Main", "prof", "-prof", "-fprof-auto-top"))
            return
        if sys.argv[1] == "trial":
            trial(root)
            return
        program = build(root, "Main", "out")
        check(program)
        if samples:
            measure(program, PRINTED if sys.argv[1] == "printed" else REQUESTS, samples, raw)
        else:
            check_places(build(root, "MainPlaces", "places"))


if __name__ == "__main__":
    main()
