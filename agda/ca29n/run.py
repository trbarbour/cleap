#!/usr/bin/env python3
"""Step CA29N: CA28M's client with one question for each decision. Compiled, checked against CA28M's account, counted and measured
(doc/reports/REPORT-CA29N.md). Run by hand; the study's check covers agda/clients/CA29N and agda/test/refused/CA29N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29n/run.py check'                 replies and payments, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29n/run.py count'                 keys compared in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29n/run.py fault'                 wrong programs; the check must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29n/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca29n/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. What a request
must print is CA28M's account, which lists the ways of the two trees and joins them. How many keys are compared is accounted for here,
from the same lists of ways.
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
from dataclasses import replace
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
old: Final = landed("ca28m")
Request = old.Request
BIG: Final = old.BIG


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29n: {message}")


def expected(r: Request) -> str:
    return old.expected(replace(r, engine="b") if r.engine == "k" else r)


# ---------------------------------------------------------------------------------------------------------------------
# The account of keys that are compared, for a budget that is enough

Node = tuple[old.Step, ...]


def splits(way: old.Way, past: dict[object, bool], fuel: int) -> list[Node]:
    """The decisions that a walk makes on this way: the key was open, and there was fuel."""
    now, made = dict(past), []
    for k, (key, bit) in enumerate(way[0]):
        if key not in now:
            if len(now) - len(past) == fuel:
                break
            made.append(way[0][:k])
        if now.setdefault(key, bit) != bit:
            break
    return made


@cache
def compared(query: str, p: int, n: int) -> tuple[int, int, int]:
    """Comparisons for the keys, for this step's questions, and the number of these questions. Nothing is decided before."""
    first, second = old.both(query, p)
    keys: list[object] = []
    finding = 0
    for node in dict.fromkeys(node for way in second for node in splits(way, {}, n)):          # in the order of the walk
        key = next(steps[len(node)][0] for steps, _ in second if len(steps) > len(node) and steps[:len(node)] == node)
        finding += keys.index(key) + 1 if key in keys else len(keys)
        if key not in keys:
            keys.insert(0, key)
    price = {key: k + 1 for k, key in enumerate(keys)}
    asked: dict[Node, int] = {}
    successes = 0
    for way in first:
        made = splits(way, {}, n)
        whole = len({key for key, _ in way[0]}) <= n and old.d.joined(way, {}) is not None
        successes += whole and way[1] is not None
        if successes >= 2:                               # the keys are known from the second success on
            asked |= {node: price.get(way[0][len(node)][0], len(keys)) for node in made}
    return finding, sum(asked.values()), len(asked)


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def copy(root: Path) -> None:
    for part in ("src", "clients", "ca29n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


def compiled(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca29n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def small(engines: str) -> list[Request]:
    """CA28M's small requests for `b`, for these engines"""
    return [replace(r, engine=e) for r in old.small() if r.engine == "b" for e in engines]


BY_HAND: Final = {("k" + r[1:] if r.startswith("b") else r): want for r, want in old.BY_HAND.items()} | {"kocnt 1 9 9 99": "not a request\n", "zocne 1 9 9 99 1": "not a request\n"}


def wrong(program: Path, engines: str) -> list[str]:
    work = {r.text(): expected(r) for r in small(engines)} | BY_HAND

    def differs(item: tuple[str, str]) -> str | None:
        sample = old.f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [d for d in pool.map(differs, work.items()) if d]


def check(program: Path) -> None:
    if found := wrong(program, "kb"):
        fail(f"{len(found)} differ, first {found[0]}")
    print(f"compared: {len({r.text() for r in small('kb')} | set(BY_HAND))} requests, half of them for CA28M's client, {len(BY_HAND)} with results written by hand; none differs", flush=True)


FAULTS: Final = (
    ("the answer of an inner decision is read for the outer one", "noted-down c i b (noted-by own cs)", "noted-down (first cs) i b (noted-by own cs)", 1),
    ("the record of the first side is used on the other one", "turn i b′ (ready v ks w (c , cs) r) = put-down i b′ c v ks w cs r", "turn i b′ (ready v ks w (c , cs) r) = ready v ks w (c , cs) r", 1),
    ("the answer for the other side is `no`", "turn i b′ (ready v ks w (c , cs) r) = put-down i b′ c v ks w cs r", "turn i b′ (ready v ks w (c , cs) r) = put-down i b′ false v ks w cs r", 1),
    ("the inner record stays after its scope", "ready v ks w cs (if-known c (in-scope-of before) r)", "ready v ks w cs r", 1),
    ("the outer record isn't restored", "ready v ks w cs (if-known c (in-scope-of before) r)", "ready v ks w cs (if-known c nothing r)", 1),
    ("an irrelevant key ends the scope", "put-down i b (known i ks) v ks w cs r", "put-down i b true v ks w cs r", 1),
    ("the decisions made before the keys were found are taken for irrelevant", "ask-all ks ((i , _) ∷ own) = known i ks , ask-all ks own", "ask-all ks ((i , _) ∷ own) = false , ask-all ks own", 1),
    ("each side asks again", "turn i b′ (ready v ks w (c , cs) r) = put-down i b′ c v ks w cs r", "turn i b′ (ready v ks w (c , cs) r) = put-down i b′ (known i ks) v ks w cs r", 0))
FIRST: Final = "-- The decisions on keys of the second tree"


def fault(root: Path, name: str, part: str, instead: str, least: int) -> str:
    source = root / "clients" / "CA29N" / "Kept.agda"
    text = source.read_text()
    if text.count(part) != 1 or text.count(FIRST) != 1:
        fail(f"the part to change isn't there once: {part}")
    if "first cs" in instead:
        text = text.replace(FIRST, "first : {own : Decisions} → Answers own → Bool\nfirst {[]}    _        = false\nfirst {_ ∷ _} (c , cs) = c\n\n" + FIRST)
        instead = instead.replace("(first cs)", "(first {own} cs)")
    source.write_text(text.replace(part, instead))
    found = wrong(compiled(root), "k")
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


def faults(directory: Path) -> None:
    right = directory / "right"
    copy(right)
    print(f"nothing is changed: {len(wrong(compiled(right), 'k'))} requests differ", flush=True)
    # A copy with what was compiled already. The proofs aren't part of the program.
    roots = [shutil.copytree(right, directory / str(k)) for k in range(len(FAULTS))]
    with ThreadPoolExecutor(3) as pool:
        for line in pool.map(lambda x: fault(x[0], *x[1]), zip(roots, FAULTS, strict=True)):
            print(line, flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Counting in the compiled program

COUNTED: Final = (("c", 12, 99), ("c", 40, 200), ("r", 3, 99), ("r", 5, 99), ("l", 12, 99), ("l", 40, 200), ("t", 12, 99), ("o", 3, 99), ("o", 5, 99))


def count(root: Path) -> None:
    program = compiled(root, "-fhpc")
    mix = (root / "ca29n" / ".hpc" / "MAlonzo.Code.CA13I.Keys.mix").read_text()
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
    known = next(k for k, box in enumerate(boxes) if re.fullmatch(r'TopLevelBox \["d_known_\d+"\]', box))

    def calls(r: Request) -> int:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=r.text() + "\n", cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(r):
                fail(f"'{r.text()}' differs")
            found = re.search(r'TixModule "MAlonzo\.Code\.CA13I\.Keys" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())
            return int(found[1].split(",")[known]) if found else 0
    print("calls of `known`, one for each key compared and one at the end of a list; credit for everything")
    print("query | CA25P | CA28M | this step | of these for finding the keys | for this step's questions | questions | the most answers kept | CA28M and this step without credit")
    for q, p, n in COUNTED:
        finding, questions, number = compared(q, p, n)
        finding, questions = finding + misses(q, p, n)[0], questions + misses(q, p, n)[1]
        s, b, k = (calls(Request(e, q, "f", p, n, budget=BIG)) for e in "sbk")
        none = [calls(Request(e, q, "f", p, n, budget=0)) for e in "bk"]
        deepest = max(len(splits(way, {}, n)) for way in old.both(q, p)[0])
        if k != finding + questions:
            fail(f"{q} {p}: counted {k}, but the account has {finding} and {questions}")
        print(f"{q} {p} | {s} | {b} | {k} | {finding} | {questions} | {number} | {deepest} | {none[0]}, {none[1]}", flush=True)


@cache
def misses(query: str, p: int, n: int) -> tuple[int, int]:
    """A question about a key that isn't there makes one call more, at the end of the list."""
    first, second = old.both(query, p)
    theirs = {key for steps, _ in second for key, _ in steps}
    keys_met: set[object] = set()
    nodes: set[Node] = set()
    successes = 0
    for way in first:
        successes += way[1] is not None and old.d.joined(way, {}) is not None and len({key for key, _ in way[0]}) <= n
        if successes >= 2:
            nodes |= {node + (way[0][len(node)][0],) for node in splits(way, {}, n)}
    for way in second:
        keys_met |= {way[0][len(node)][0] for node in splits(way, {}, n)}
    return len(keys_met), sum(node[-1] not in theirs for node in nodes)


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

def asking(query: str, more: str, p: int, n: int, times: int, j: int = BIG, demand: str = "s") -> list[Request]:
    """The search and CA25P's client, and then CA28M's and this one, each with a budget for everything, half of it, and nothing"""
    price = old.whole_price(query, p, n)
    return [Request(e, query, more, p, n, j, budget, demand=demand, times=times) for e, budget in (("a", 0), ("s", 0), ("b", BIG), ("k", BIG), ("b", price // 2), ("k", price // 2), ("b", 0), ("k", 0))]


PLAN: Final = [
    Request("a", "c", "c", 0, 0),                                          # hardly more than the start of the program
    *asking("c", "f", 40, 200, 2), *asking("c", "c", 40, 200, 2),          # 41 records in turn; the client always fails, or goes on
    *asking("c", "c", 40, 200, 2, 0, "1"),                                 # it goes on from the last first numbers only: the first answer
    *asking("r", "f", 5, 99, 4),                                           # 1,023 records, each used once, ten decisions deep
    *asking("l", "f", 40, 200, 2),                                         # one record; no key of the first tree is relevant
    *asking("t", "f", 60, 200, 4),                                         # no record serves twice
    *asking("o", "f", 6, 99, 4)]                                           # an outer record that is found again behind inner ones
MEMORY: Final = [r for q, p, n in (("c", 40, 200), ("r", 5, 99), ("o", 6, 99)) for r in asking(q, "f", p, n, 1) if r.budget in (0, BIG)]


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {r: expected(r) for r in PLAN}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in PLAN if turn % 2 else reversed(PLAN):
                sample = old.f.run(program, r.text())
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
    start = statistics.median(1000 * float(row["elapsed s"]) for row in groups[PLAN[0].text()])
    print("request | elapsed ms, median (range) | without the start, for one time | allocated MB")
    for r in PLAN:
        times = [1000 * float(row["elapsed s"]) for row in groups[r.text()]]
        print(f"{r.text()} | {old.b.spread(times)} | {(statistics.median(times) - start) / r.times:.2f} | {statistics.median(float(row['allocated MB']) for row in groups[r.text()]):.1f}")


def memory(program: Path) -> None:
    print("request | live MB, sampled | collections in that run")
    for r in MEMORY:
        _, seen = old.b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        print(f"{r.text()} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


def main() -> None:
    match sys.argv[1:]:
        case ["table", raw]:
            table_of(Path(raw))
            return
        case ["check" | "memory" | "count" | "fault"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault or table <raw.csv>")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        if sys.argv[1] == "fault":
            faults(root)
            return
        copy(root)
        if sys.argv[1] == "count":
            count(root)
            return
        program = compiled(root)
        match sys.argv[1:]:
            case ["check"]:
                check(program)
            case ["memory"]:
                memory(program)
            case ["measure", rounds, raw] if int(rounds) >= 1:
                measure(program, int(rounds), Path(raw))


if __name__ == "__main__":
    main()
