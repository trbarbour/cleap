#!/usr/bin/env python3
"""Step CA12I: the three ways to make the two states of a choice, compiled, compared with accounts that share no code with
them, and measured (doc/reports/REPORT-CA12I.md). Run by hand; the study's check covers agda/clients/CA12I and
agda/test/refused/CA12I only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca12i/run.py check'                        a minute
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12i/run.py measure <samples> <raw.csv>'  the check, then half a minute a sample
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12i/run.py memory'                       live data, collections and RSS
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12i/run.py stack'                        allocation with and without the stack
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12i/run.py entries'                      how often each function is entered

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run, and the answers of the landed workloads, are those of agda/ca10f/run.py.
"""
import csv
import importlib.util
import json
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
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

WAYS: Final = {"i": "two inserts", "p": "one path", "b": "both at once"}
JOINS: Final = {"s": "strict", "w": "waiting"}
ENGINES: Final = [way + join for join in JOINS for way in WAYS]
KEYS: Final = 200           # of the members x and h
LEFTS: Final = 65           # of the member w


def fail(message: str) -> NoReturn:
    sys.exit(f"ca12i: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

def answers(member: str, n: int, fuel: int) -> tuple[str, list[tuple[int, ...]]]:
    match member:
        case "d":
            return f.predicted("u", 3, fuel)        # `upTo 3`, whatever n is
        case "x":
            return f.predicted("u", KEYS, fuel)
        case "h":
            return ("exhausted", [(0,)]) if fuel >= 1 else ("cut", [])
        case "w":
            return ("exhausted", [(0,)]) if fuel >= LEFTS else ("cut", [])
        case _:
            return f.predicted(member, n, fuel)


def expected(request: str) -> str:
    """`request` without its engine: <member><demand> <n> <fuel>."""
    letters, n, fuel = request.split()
    status, found = answers(letters[0], int(n), int(fuel))
    if letters[1] == "1":
        return f.rendered("", found[:1]).strip() + "\n" if found else "none\n"
    return f.rendered(status, found) if letters[1] == "r" else f.totals(status, found)


# ---------------------------------------------------------------------------------------------------------------------
# The tally, on trees written here. A trie is not built: its nodes are the beginnings of the keys decided so far.

Key = tuple[bool, ...]
Node = tuple[Key, Callable[[], "Node"], Callable[[], "Node"]] | None        # None: an answer or a failure


def draw(m: int, s: Key, then: Callable[[int], Node]) -> Node:
    return then(0) if m == 0 else (s, lambda: then(m), lambda: draw(m - 1, (False, True, *s), then))


def chained(keys: list[Key]) -> Node:
    return (keys[0], lambda: None, lambda: chained(keys[1:])) if keys else None


def leftmost(keys: list[Key]) -> Node:
    return (keys[0], lambda: leftmost(keys[1:]), lambda: None) if keys else None


def sparse(n: int) -> list[Key]:
    key = (False, True) * n + (False,)
    keys = []
    for depth in range(n, n + KEYS):
        keys.append(key)
        x = (depth ** 3 + 5 * depth) % 1009
        key = (x % 2 == 1, x // 2 % 2 == 1, *key)
    return keys


def tree(member: str, n: int) -> Node:
    match member:
        case "u":
            return draw(n, (False,), lambda _: None)
        case "t":
            p, q = (False,) * 3, (False, False, True, True, False)
            return draw(n, p, lambda x: draw(n, p, lambda bound: draw(bound, q, lambda _: None)))
        case "x":
            return chained(sparse(n))
        case "h":
            return chained([(False, True) * n] * (KEYS + 1))
        case "w":
            return leftmost([(False, True) * (n + k) for k in range(LEFTS - 1, -1, -1)])
    fail(f"no tree for {member}")


def tally(node: Node, fuel: int, past: dict[Key, bool], inner: frozenset[Key]) -> tuple[int, ...]:
    """Choices, splits, nodes and leaves seen, nodes built, of these in place of an old one, cells of paths, most cells held."""
    if node is None:
        return (0,) * 7
    key, left, right = node
    old = next((k + 1 for k in range(len(key), -1, -1) if key[:k] in inner), 0)      # nodes on the way; what begins a key is closed downwards
    seen = old + (0 if old == len(key) + 1 else 1)
    if key in past:
        c, s, v, b, r, q, h = tally((right if past[key] else left)(), fuel, past, inner)
        return c + 1, s, v + seen, b, r, q, h
    if fuel == 0:
        return 1, 0, seen, 0, 0, seen, 0
    grown = inner | {key[:k] for k in range(len(key) + 1)}
    one, two = (tally(side(), fuel - 1, {**past, key: way}, grown) for side, way in ((left, False), (right, True)))
    new = (1, 1, seen, 2 * (len(key) + 1), 2 * old, seen)
    return *(a + b + c for a, b, c in zip(new, one, two)), max(seen + one[6], two[6])


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, out: str, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / out}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca12i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / out / "Main"


def prints(program: Path, request: str, want: str) -> None:
    sample = f.run(program, request)
    if sample is None:
        fail(f"'{request}' was stopped by a limit")
    if sample.output != want:
        fail(f"'{request}' prints {sample.output[:200]!r}; expected {want[:200]!r}")


COUNTED: Final = [("u", 0, 0), ("u", 9, 9), ("u", 40, 40), ("u", 40, 20), ("t", 3, 4), ("t", 3, 2), ("t", 16, 17), ("t", 16, 8),
                  ("t", 32, 33), ("x", 0, 200), ("x", 50, 200), ("x", 50, 70), ("h", 0, 1), ("h", 60, 1), ("h", 60, 0),
                  ("w", 0, 65), ("w", 60, 65), ("w", 60, 30)]


def check(program: Path) -> None:
    cases = [(member, n, fuel) for member in f.NAMES for n in range(6) for fuel in range(f.enough(member, n) + 2)]
    cases += [("u", n, fuel) for n in (40, 200) for fuel in (0, n // 2, n, n + 1)]
    cases += [("d", n, fuel) for n in (0, 1, 50, 3000) for fuel in range(5)]
    cases += [("x", n, fuel) for n in (0, 1, 50, 3000) for fuel in (0, 1, 100, 199, 200, 201)]
    cases += [("h", n, fuel) for n in (0, 1, 50, 3000) for fuel in range(3)]
    cases += [("w", n, fuel) for n in (0, 1, 50, 1000) for fuel in (0, 1, 64, 65, 66)]
    work = [(f"{engine}{m}{demand} {n} {fuel}", expected(f"{m}{demand} {n} {fuel}"))
            for m, n, fuel in cases for demand in "rv1" for engine in (*ENGINES, "ls")]
    work += [(f"is{m}c {n} {fuel}", " ".join(map(str, tally(tree(m, n), fuel, {}, frozenset()))) + "\n") for m, n, fuel in COUNTED]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda item: prints(program, *item), work))
    print(f"check: {len(work)} runs printed what was expected: {len(cases)} cases in three demands on {len(ENGINES)} searches and "
          f"the runtime's own, and {len(COUNTED)} tallies")
    code = program.parent / "MAlonzo" / "Code"
    proofs = [m for m in ("CA12I/Equations", "CA12I/Agreement", "CA10D/Agreement", "CA10J/Agreement", "Translated", "Cubical")
              if (code / m).exists() or (code / f"{m}.hs").exists()]
    if proofs:
        fail(f"proofs are compiled into the measured program: {proofs}")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

REQUESTS: Final = [
    *(f"uv {n} {n}" for n in (100, 300, 600, 900, 1500)), "uv 1500 750", *(f"tv {n} {n + 1}" for n in (16, 32, 64, 128)), "tv 128 64",
    *(f"dv {n} 3" for n in (1000, 10000, 100000)), *(f"xv {n} 200" for n in (1000, 10000, 100000)),
    *(f"hv {n} 1" for n in (1000, 10000)), *(f"wv {n} 65" for n in (100, 1000, 10000)),
    "u1 1500 1500", "t1 128 129", "d1 100000 3", "x1 10000 200"]


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.1f} ({min(values):.1f}-{max(values):.1f})"


def measure(program: Path, samples: int, raw: Path) -> None:
    want = {request: expected(request) for request in REQUESTS}
    taken: dict[tuple[str, str], list[f.Sample]] = {(r, e): [] for r in REQUESTS for e in ENGINES}
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {f.TIME_LIMIT:.0f} s, "
          f"heap {f.MEMORY_LIMIT}; one warm-up, then {samples} rounds; GHC's default flags with -rtsopts")
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "engine", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):
            for request in REQUESTS if turn % 2 else reversed(REQUESTS):
                for engine in ENGINES[turn % 6:] + ENGINES[:turn % 6]:
                    sample = f.run(program, engine + request)
                    if sample is None:
                        fail(f"'{engine}{request}' was stopped by a limit")
                    if sample.output != want[request]:
                        fail(f"'{engine}{request}' prints {sample.output[:200]!r}")
                    if turn:
                        taken[request, engine].append(sample)
                        table.writerow([turn, engine, request, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print("censored or skipped: none")
    print("request | join | way | elapsed ms: median (range) | cpu ms: median (range) | allocated MB | held MB")
    for (request, engine), runs in taken.items():
        print(f"{request} | {JOINS[engine[1]]} | {WAYS[engine[0]]} | {spread([1000 * s.elapsed for s in runs])} | {spread([1000 * s.cpu for s in runs])} | "
              f"{statistics.median(s.allocated for s in runs):.2f} | {statistics.median(s.held for s in runs):.1f}")



# The kernel's peak of a process begins with that of the one that started it, so a small one stands between.
LAUNCHER: Final = """
import json, os, sys
pid = os.posix_spawn(sys.argv[1], sys.argv[1:], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, "/dev/null", os.O_WRONLY, 0)])
_, status, usage = os.wait4(pid, 0)
print(json.dumps([status, usage.ru_maxrss]))
"""


def peak(program: Path, request: str, *options: str) -> tuple[float, dict[str, str]]:
    """Resident megabytes, and what the runtime system says."""
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([sys.executable, "-I", "-S", "-c", LAUNCHER, str(program), "+RTS", f"-M{f.MEMORY_LIMIT}", f"-t{numbers}",
                               "--machine-readable", *options, "-RTS"], input=request + "\n", capture_output=True, text=True, check=True)
        status, kilobytes = json.loads(done.stdout)
        if status != 0:
            fail(f"'{request}' failed")
        return kilobytes / 1024, dict(f.eval_pairs("\n".join(numbers.read_text().splitlines()[1:])))


def memory(program: Path) -> None:
    floor, _ = peak(program, "-")
    print(f"a request that is refused: {floor:.1f} MiB resident, which bounds from below what can be seen")
    print("request | join | way | resident MiB, default flags | live MB, sampled | collections in that run")
    for request in ("uv 600 600", "tv 128 129", "dv 100000 3", "xv 10000 200", "hv 10000 1", "wv 1000 65", "wv 10000 65"):
        for engine in ENGINES:
            resident, _ = peak(program, engine + request)
            _, seen = peak(program, engine + request, "-G1", "-A64k", "-F0.1")
            print(f"{request} | {JOINS[engine[1]]} | {WAYS[engine[0]]} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


def stack(program: Path) -> None:
    """A deep recursion takes its stack from the heap, in pieces that count as allocated. With one piece that is large enough
    for the whole run the rest is what the program itself allocates."""
    one = ("-ki64m", "-kc64m")
    idle = f.run(program, "-", one)
    if idle is None:
        fail("the empty request was stopped")
    print("request | way | allocated MB, default stack | allocated MB, one piece of stack, less what a refused request takes")
    for request in ("hv 10000 1", "dv 100000 3", "xv 100000 200", "wv 10000 65", "uv 1500 1500", "tv 128 129"):
        for way in WAYS:
            usual, whole = f.run(program, f"{way}s{request}"), f.run(program, f"{way}s{request}", one)
            if usual is None or whole is None:
                fail(f"'{request}' was stopped by a limit")
            print(f"{request} | {WAYS[way]} | {usual.allocated:.3f} | {whole.allocated - idle.allocated:.3f}")


def entries(program: Path) -> None:
    """GHC's count of entries, with a cost centre at each top-level function."""
    names = ("at", "put", "descend", "fill", "twins")
    print("request | " + " | ".join(names))
    for request in ("uv 300 300", "tv 32 33", "xv 1000 200", "hv 1000 1", "wv 1000 65", "u1 300 300", "t1 32 33"):
        for engine in ("iw", "pw", "bw"):
            subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=f"{engine}{request}\n", text=True, cwd=program.parent, check=True, stdout=subprocess.DEVNULL)
            totals = dict.fromkeys(names, 0)
            for row in (program.parent / "Main.prof").read_text().split("COST CENTRE")[2].splitlines()[1:]:
                found = re.match(r"\s*du?_(\w+?)_\d+\s+MAlonzo\.Code\.(?:CA10D\.Trie|CA12I\.Descent)\s+\S+\s+\d+\s+(\d+)\s", row)
                if found and found[1] in totals:
                    totals[found[1]] += int(found[2])
            print(f"{engine}{request} | " + " | ".join(str(totals[name]) for name in names), flush=True)


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" | "stack" | "entries"]:
            pass
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `stack`, `entries`, or `measure <samples, at least 5> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca12i"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        match sys.argv[1]:
            case "entries":
                entries(build(root, "prof", "-prof", "-fprof-auto-top"))
            case "memory":
                memory(build(root, "out"))
            case "stack":
                stack(build(root, "out"))
            case _:
                program = build(root, "out")
                check(program)
                if samples:
                    measure(program, samples, raw)


if __name__ == "__main__":
    main()
