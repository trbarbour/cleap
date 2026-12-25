#!/usr/bin/env python3
"""Step CA14G: depth-first search with a limit that is raised, compiled, compared with an account that shares no code with
it, and measured (doc/reports/REPORT-CA14G.md). Run by hand; the study's check covers agda/clients/CA14G and
agda/test/refused/CA14G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca14g/run.py check'                 rounds, answers, transitions, what is held; 1 minute
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14g/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds; 2 minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14g/run.py memory'                resident and live memory, not timed; 1 minute
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14g/run.py stopped'               what has no first answer within 20 seconds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14g/run.py fault'                 two wrong searches; the check must see them
    python3 agda/ca14g/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, and how its memory is read is CA13B's, as are the trees of the generated programs.
"""
import csv
import importlib.util
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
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
b: Final = landed("ca13b")
f: Final = b.f
Choice = b.Choice
Answer = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca14g: {message}")


@dataclass(frozen=True)
class Request:
    engine: str       # d, k, r or b
    growth: str       # c or e
    member: str
    p: int
    h: int
    n: int
    g: int
    k: int
    q: int

    def text(self, demand: str) -> str:
        return f"{self.engine}{self.growth}{self.member}{demand} {self.p} {self.h} {self.n} {self.g} {self.k} {self.q}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. Each answer has a price, from CA10F's inequalities or from the shape of the tree. It belongs to the first
# round whose limit reaches that price, and in a round the answers have the order of the tree. No search is made.

def priced(member: str, p: int, h: int) -> list[tuple[Answer, int]]:
    match member:
        case "t" | "u" | "i":
            return f.priced(member, p)
        case "c":
            return f.priced("u", p)
        case "h":
            return [((0,), p)]
        case "f":
            return [((1,), p)] * 2 ** p
    fail(f"no member {member}")


def need(member: str, p: int, h: int) -> int:
    """The least limit at which nothing is left."""
    if member == "h":
        return p + h if p else 0
    return p if member == "f" else max(cost for _, cost in priced(member, p, h))


def limits(r: Request, end: int) -> list[int]:
    """Those of the rounds up to the one that ends the search."""
    found, step = [r.n], r.g
    while r.engine != "d" and found[-1] < end:
        found.append(found[-1] + step + 1)
        step = 2 * step + 1 if r.growth == "e" else step
    return found


def rounds(r: Request) -> tuple[str, list[list[Answer]]]:
    """How it ends, and the answers of each round. With q = 1 the client stops exactly at the k-th answer."""
    end = need(r.member, r.p, r.h)
    every = priced(r.member, r.p, r.h)
    found, last = [], -1
    count = 0
    for limit in limits(r, end):
        this = [answer for answer, cost in every if last < cost <= limit]
        if r.k and count + len(this) >= r.k:
            return "enough", [*found, this[:r.k - count]]
        found.append(this)
        count += len(this)
        last = limit
    return "exhausted" if last >= end else "cut", found


def shown(a: Answer) -> str:
    return str(a[0]) if len(a) == 1 else f"({a[0]},{a[1]})"


def rendered(r: Request) -> str:
    status, found = rounds(r)
    return "; ".join("".join(shown(a) + " " for a in this) for this in found) + status + "\n"


def totals(r: Request) -> str:
    status, found = rounds(r)
    flat = [a for this in found for a in this]
    return f"{status} {len(flat)} {sum(map(sum, flat))}\n"


# How many transitions there are and what is held, from a recursive walk that has no frontier. `beyond` is how many
# subtrees the calls above have still to visit.

def tree(member: str, p: int, h: int) -> object:
    def bushy(h: int, i: str) -> object:
        return None if h == 0 else Choice(i, lambda: bushy(h - 1, "0" + i), lambda: bushy(h - 1, "1" + i))

    def hidden(p: int, i: str) -> object:
        return (0,) if p == 0 else Choice(i, lambda: bushy(h, "0" + i), lambda: hidden(p - 1, "1" + i))

    def flood(p: int, i: str) -> object:
        return (1,) if p == 0 else Choice(i, lambda: flood(p - 1, "0" + i), lambda: flood(p - 1, "1" + i))

    match member:
        case "h":
            return hidden(p, "")
        case "f":
            return flood(p, "")
    return b.tree(member, p, h)


@dataclass(frozen=True)
class Visit:
    answer: bool
    beyond: int                                          # pending after it, here
    waits: tuple[object, dict[str, bool]] | None         # what the limit leaves here


def walk(node: object, fuel: int, past: dict[str, bool], beyond: int) -> Iterator[Visit]:
    if not isinstance(node, Choice):
        yield Visit(node is not None, beyond, None)
    elif node.name in past:
        yield Visit(False, beyond + 1, None)
        yield from walk((node.right if past[node.name] else node.left)(), fuel, past, beyond)
    elif fuel == 0:
        yield Visit(False, beyond, (node, past))
    else:
        yield Visit(False, beyond + 2, None)
        yield from walk(node.left(), fuel - 1, past | {node.name: False}, beyond + 1)
        yield from walk(node.right(), fuel - 1, past | {node.name: True}, beyond)


def steps(r: Request) -> str:
    """Rounds, transitions, and the most that is held after one of them, up to the k-th answer."""
    root = tree(r.member, r.p, r.h)
    done = most = count = 0
    last: int | None = None
    left: list[tuple[object, dict[str, bool]]] = []
    all_limits = limits(r, need(r.member, r.p, r.h))
    for number, limit in enumerate(all_limits, 1):
        if r.engine == "k" and last is not None:
            parts = []
            for node, past in left:
                parts += [(node.left, past | {node.name: False}), (node.right, past | {node.name: True})]
            visits = (v for j, (side, past) in enumerate(parts) for v in walk(side(), limit - last - 1, past, len(parts) - j - 1))
        else:
            visits = walk(root, limit, {}, 0)
        left = []
        # When it begins at the root, the answers of earlier rounds are met again; their price tells them apart.
        prices = [cost for _, cost in priced(r.member, r.p, r.h) if cost <= limit and (r.engine != "k" or last is None or cost > last)]
        place = 0
        for v in visits:
            done += 1
            if v.waits:
                left.append(v.waits)
            most = max(most, v.beyond + (len(left) if r.engine == "k" else 0))
            if v.answer:
                fresh = last is None or prices[place] > last
                place += 1
                count += fresh
                if fresh and r.k and count >= r.k:
                    return f"{number} {done} {most}\n"
        last = limit
    return f"{len(all_limits)} {done} {most}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca14g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# Written by hand from the meaning of the requests, not from a run.
BY_HAND: Final = {
    "kcur 2 0 0 0 0 1": "; 2 ; 1 0 exhausted", "bcur 2 0 0 0 0 1": "; 2 ; 1 0 exhausted", "dcur 2 0 1 0 0 1": "2 cut",
    "kcur 2 0 2 0 0 1": "2 1 0 exhausted", "keur 4 0 1 0 0 1": "4 ; 3 ; 2 1 0 exhausted", "kcur 2 0 0 0 1 1": "; 2 enough",
    # A chain of two. From the root: 1, 3 and 5 transitions. Going on: 1, 2 and 2, and after each of them one subtree is held.
    "rchs 2 0 0 0 0 1": "3 9 2", "kchs 2 0 0 0 0 1": "3 5 1",
    "kcur 2 0 0 0 0 0": "not a request", "xcur 2 0 0 0 0 1": "not a request", "kxur 2 0 0 0 0 1": "not a request", "kcxr 2 0 0 0 0 1": "not a request"}


def small() -> list[Request]:
    sizes = [("u", p, 0) for p in range(5)] + [("t", p, 0) for p in range(4)] + [("i", p, 0) for p in range(3)] + \
            [("c", p, h) for p in (0, 3) for h in (0, 5)] + [("h", p, h) for p in range(4) for h in range(4)] + [("f", p, 0) for p in range(5)]
    found = []
    for member, p, h in sizes:
        for n in sorted({0, 1, need(member, p, h)}):
            found.append(Request("d", "c", member, p, h, n, 0, 0, 1))
            for growth, g in (("c", 0), ("c", 1), ("c", 4), ("e", 0)):
                found += [Request(e, growth, member, p, h, n, g, k, 1) for e in "krb" for k in (0, 1, 3)]
    return found


def wrong(program: Path) -> list[str]:
    """The requests that aren't answered as expected."""
    work = [(request, want + "\n") for request, want in BY_HAND.items()]
    for r in small():
        work += [(r.text("r"), rendered(r)), (r.text("v"), totals(r))]
        if r.member != "i":
            work.append((r.text("s"), steps(r)))
    work += [(Request(e, "c", "t", 3, 0, 0, 0, 0, q).text("v"), totals(Request(e, "c", "t", 3, 0, 0, 0, 0, q))) for e in "krb" for q in (2, 3, 7, 1000)]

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
    own = sorted(p.stem for p in (code / "CA14G").glob("*.hs"))
    if own != ["Machine", "Program", "Workloads"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: of this step {', '.join(own)}, and no proof", flush=True)


def fault(root: Path) -> None:
    """Each fault is one change of one line."""
    file = root / "clients" / "CA14G" / "Machine.agda"
    text = file.read_text()
    for name, old, new in (("the open choice isn't paid for", "raise g (state vs [] ws)        = state vs (opened g ws []) []", "raise g (state vs [] ws)        = state vs (opened (suc g) ws []) []"),
                           ("old answers are given again", "landed (before _ _) v vs s k = state vs s k", "landed (before _ _) v vs s k = state (v ∷ vs) s k")):
        if text.count(old) != 1:
            fail(f"the fault was not put in: {name}")
        file.write_text(text.replace(old, new))
        found = wrong(build(root))
        if not found:
            fail(f"not noticed: {name}")
        print(f"{name}: noticed; {found[0]}")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
PLAN: Final = [
    # an answer of price 16 or 12, beside trees of 2^40 leaves that only fail
    *(R(e, "c", "h", 16, 40, 0, 0, 1, 100) for e in "krb"), *(R(e, "e", "h", 12, 40, 1, 0, 1, 100) for e in "krb"), *(R(e, "c", "h", 12, 40, 0, 0, 1, 100) for e in "krb"),
    # a chain of 200 choices with its answer at the end
    R("d", "c", "h", 200, 0, 200, 0, 1, 100), *(R(e, w, "h", 200, 0, n, 0, 1, 100) for w, n in (("c", 0), ("e", 1)) for e in "krb"),
    # 2^14 answers, all of price 14: the first
    R("d", "c", "f", 14, 0, 14, 0, 1, 1), *(R(e, "c", "f", 14, 0, 0, 0, 1, 1) for e in "krb"),
    # generated: every answer of the shared triangle
    R("d", "c", "t", 96, 0, 97, 0, 0, 100), *(R("k", w, "t", 96, 0, n, 0, 0, 100) for w, n in (("c", 0), ("e", 1))), *(R(e, "e", "t", 96, 0, 1, 0, 0, 100) for e in "rb"),
    *(R(e, "c", "t", 32, 0, 0, 0, 0, 100) for e in "krb"), R("d", "c", "t", 32, 0, 33, 0, 0, 100),
    # generated: a number up to 8, after 100 000 calls
    R("d", "c", "c", 8, 100000, 8, 0, 0, 100), *(R(e, w, "c", 8, 100000, n, 0, 0, 100) for w, n in (("c", 0), ("e", 1)) for e in "krb")]
MEMORY: Final = [*(R(e, "c", "h", p, 40, 0, 0, 1, 100) for p in (12, 14, 16, 18) for e in "krb"), *(R(e, "c", "t", 96, 0, 0, 0, 0, 100) for e in "k"),
                 R("d", "c", "t", 96, 0, 97, 0, 0, 100), R("d", "c", "f", 40, 0, 40, 0, 1, 1)]
STOPPED: Final = [R("d", "c", "h", 3, 40, 43, 0, 1, 100), R("k", "c", "h", 3, 40, 0, 0, 1, 100), R("k", "c", "f", 40, 0, 0, 0, 1, 100),
                  R("b", "c", "f", 40, 0, 0, 0, 1, 100), R("d", "c", "f", 40, 0, 40, 0, 1, 100)]


def expected(r: Request) -> str:
    """Answers for a slice of q > 1 can be more than k, so these requests ask for one answer that is alone in its round, or for all."""
    if r.member == "f":
        return "enough 1 1\n"
    return totals(r)


def measure(program: Path, samples: int, raw: Path) -> None:
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in PLAN if turn % 2 else reversed(PLAN):
                sample = f.run(program, r.text("v"))
                if sample is None or sample.output != expected(r):
                    fail(f"'{r.text('v')}' prints {sample.output[:200] if sample else 'nothing'!r}")
                if turn:
                    table.writerow([turn, r.text("v"), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured: {len(PLAN)} requests, one warm-up and {samples} rounds, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | elapsed ms, median (range) | allocated MB")
    for request, rows in ((r.text("v"), groups[r.text("v")]) for r in PLAN):
        print(f"{request} | {b.spread([1000 * float(row['elapsed s']) for row in rows])} | {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def memory(program: Path) -> None:
    print("request | resident MiB, default flags | live MB, sampled | collections in that run | rounds, transitions, most subtrees held")
    for r in MEMORY:
        resident, _ = b.peak(program, r.text("v"), expected(r))
        _, seen = b.peak(program, r.text("v"), expected(r), "-G1", "-A256k", "-F0.1") if r.member != "h" or r.p < 18 else b.peak(program, r.text("v"), expected(r), "-A1m")
        one = R(r.engine, r.growth, r.member, r.p, r.h, r.n, r.g, r.k, 1)
        counted = f.run(program, one.text("s"))
        print(f"{r.text('v')} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']} | {counted.output.strip() if counted else 'stopped'}", flush=True)


def stopped(program: Path) -> None:
    f.TIME_LIMIT = 20.0
    with ThreadPoolExecutor(3) as pool:
        for r, sample in zip(STOPPED, pool.map(lambda r: f.run(program, r.text("v")), STOPPED), strict=True):
            print(f"{r.text('v')} | " + (f"{sample.output.strip()}, {1000 * sample.elapsed:.1f} ms" if sample else f"no answer: stopped at {f.TIME_LIMIT:.0f} s or {f.MEMORY_LIMIT}"))


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" | "stopped" | "fault"]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `stopped`, `fault`, `table <raw.csv>`, or `measure <samples, at least 7> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca14g"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        if sys.argv[1] == "fault":
            fault(root)
            return
        program = build(root)
        match sys.argv[1]:
            case "memory":
                memory(program)
            case "stopped":
                stopped(program)
            case _:
                check(program)
                if samples:
                    measure(program, samples, raw)


if __name__ == "__main__":
    main()
