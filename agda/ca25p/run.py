#!/usr/bin/env python3
"""Step CA25P: records in scope for a client that goes on at every pair, compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA25P.md). Run by hand; the study's check covers
agda/clients/CA25P and agda/test/refused/CA25P only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25p/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25p/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25p/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25p/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25p/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca25p/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the ways of the two trees are listed by CA24N's account.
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
    sys.exit(f"ca25p: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # g, a, o, e, s, S, R or w
    query: str         # l, c, t, e, r or d
    more: str          # c, r or f
    p: int
    n: int
    j: int             # the client goes on only from first numbers up to this one
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # 1, 2, s, l or t
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.more}{self.before}{self.demand} {self.p} {self.n} {self.j} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. CA24N's lists the ways of each tree and joins them, and doesn't search. What goes on from a pair is worked out here:
# a coin takes one more unit, and a pair that is searched again under its own decisions is found once, without a cost.

@cache
def account(query: str, more: str, p: int, n: int, j: int, before: str) -> tuple[str, list[tuple[int, int]]]:
    how, pairs, _ = d.account(query, p, n, before)
    found: list[tuple[int, int]] = []
    for x, y, left, _ in pairs:
        if x > j or more == "f":
            continue
        if more == "r":
            found.append((2 * x, 2 * y))
        elif left:
            found += [(x + y, 0), (x + y, 1)]
        else:
            how = "cut"
    return how, found


def states(r: Request) -> str:
    """The bits are the newest first: the pair's own, then the caller's two."""
    how, pairs, _ = d.account(r.query, r.p, r.n, r.before)
    first = d.both(r.query, r.p)[0]
    caller = "1" + (r.before if r.before != "n" and first[0][0] else "")
    return ("".join(f"{x},{y}:{left}:{bits}{caller} " for x, y, left, bits in pairs) + how + "\n") * r.times


def expected(r: Request) -> str:
    if r.demand == "t":
        return "not a request\n" if r.engine == "g" else states(r)
    how, answers = account(r.query, r.more, r.p, r.n, r.j, r.before)
    match r.demand:
        case "l":
            return ("".join(f"{x},{y} " for x, y in answers) + how + "\n") * r.times
        case "1" | "2":
            how, answers = "exhausted", answers[:int(r.demand)]
    return f"{how} {r.times * len(answers)} {r.times * sum(x for x, _ in answers)} {r.times * sum(y for _, y in answers)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca25p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca25p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "slcnl 1 3 1 1": "1,0 1,1 0,0 0,1 cut\n", "slrnl 1 2 1 1": "2,0 0,0 cut\n", "scrnl 1 3 1 1": "2,2 2,0 0,2 0,0 0,0 exhausted\n",
    "strnl 1 2 1 1": "2,2 2,0 0,0 exhausted\n", "stcnl 1 2 1 1": "0,0 0,1 cut\n", "scfnl 1 2 1 1": "cut\n", "scfnl 1 3 1 1": "exhausted\n", "gtrn1 1 2 0 3": "exhausted 3 0 0\n",
    "sernl 1 3 3 1": "0,0 0,2 2,0 2,2 4,4 4,6 6,4 6,6 exhausted\n", "srrnl 1 3 3 1": "0,0 0,2 2,4 2,6 4,0 4,2 6,4 6,6 exhausted\n", "srrnl 1 3 1 1": "0,0 0,2 2,4 2,6 exhausted\n",
    "srcnt 1 3 1 1": "0,0:0:0001 0,1:0:1001 1,2:0:0101 1,3:0:1101 2,0:0:0011 2,1:0:1011 3,2:0:0111 3,3:0:1111 exhausted\n",
    "ser1l 1 2 3 1": "4,4 4,6 6,4 6,6 exhausted\n", "sec1t 1 2 3 1": "2,2:0:0011 2,3:0:1011 3,2:0:0111 3,3:0:1111 exhausted\n", "sdrnl 1 2 1 1": "2,0 2,2 0,0 0,2 exhausted\n",
    "gernt 1 3 1 1": "not a request\n", "xerns 1 3 1 1": "not a request\n", "sxrns 1 3 1 1": "not a request\n", "sexns 1 3 1 1": "not a request\n", "serns 1 3 1": "not a request\n"}


ENGINES: Final = "gaoesSRw"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 4, 5, 6, 9)] + [(3, 5), (3, 7), (3, 9)]
    return [Request(e, q, m, p, n, j, before, demand, 2 if demand == "s" else 1) for p, n in sizes for q in "lcterd" for before in "n01" for e in ENGINES
            for m, j, demand in [(m, j, demand) for m in "crf" for j in ((99, p // 2) if m != "f" else (99,)) for demand in "s1l"] + ([("c", 0, "t")] if e != "g" else [])]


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


# Each replaces a part of a copy of the sources: the module, the part and what is put there. Where a proof would refuse it, it is
# done in the program instead.
SCOPE: Final = "clients 's' go t u n = just λ δ → Joining.in-scope go n δ t u\n"
FAULTS: Final = (
    ("no decision is noted", SCOPE, "clients 's' go t u n = just λ δ → Joining.joining go (λ _ → false) n δ t (trimmed n δ u)\n"),
    ("the client gets the fuel of the whole", SCOPE, "clients 's' go t u n = just λ δ → Joining.in-scope (λ m ε a b → go n ε a b) n δ t u\n"),
    ("the client gets the caller's decisions only", SCOPE, "clients 's' go t u n = just λ δ → Joining.in-scope (λ m ε a b → go m δ a b) n δ t u\n"),
    ("a cut before a pair is forgotten", SCOPE, "clients 's' go t u n = just λ δ → Joining.in-scope (λ m ε a b _ next → go m ε a b exhausted next) n δ t u\n"))


def fault(name: str, line: str, instead: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA25P" / "Program.agda"
        text = source.read_text()
        if text.count(line) != 1:
            fail(f"the place to change isn't there once: {line}")
        source.write_text(text.replace(line, instead))
        found = wrong(build(root), "s")            # the other engines aren't changed
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


def asking(engines: str, query: str, more: str, p: int, n: int, first: int, every: int, j: int = 1000000000, before: str = "n") -> list[Request]:
    """The first answer, `first` times, and all answers, `every` times"""
    return [R(e, query, more, p, n, j, before, demand, times) for demand, times in (("1", first), ("s", every)) for e in engines]


PLAN: Final = [
    *asking(ENGINES, "c", "c", 40, 200, 40, 2),          # one shared draw, and draws of their own
    *asking(ENGINES, "c", "r", 40, 200, 40, 2),          # the same, and the client reads all keys again
    *asking(ENGINES, "c", "f", 40, 200, 2, 2),           # the same, and the client always fails
    *asking(ENGINES, "e", "c", 5, 99, 40, 2),            # the common keys at the start
    *asking(ENGINES, "r", "c", 5, 99, 40, 2),            # the common keys at the end
    *asking(ENGINES, "t", "c", 60, 200, 40, 4),          # every decision is on a common key, so no record serves twice
    *asking(ENGINES, "l", "c", 40, 200, 40, 2),          # no common key
    *asking(ENGINES, "d", "c", 8, 99, 40, 10),           # no common key, few first successes
    *asking(ENGINES, "c", "c", 40, 200, 20, 2, 0)]       # a shared draw, and the client goes on from the last first number only
MEMORY: Final = [R(e, "c", "c", 40, 200, 1000000000) for e in ENGINES]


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

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather",), "CA22K.Condition": ("trimmed",), "CA13I.Keys": ("known",), "CA23R.Streams": ("through",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca25p" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [R(e, q, m, p, 99, 1000000000, "n", demand) for q, p in (("c", 12), ("e", 3), ("r", 3), ("t", 12)) for m in "cf" for demand in "1s" for e in ENGINES if m == "c" or demand == "s"]:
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
