#!/usr/bin/env python3
"""Step CA26M: which draws come first, read off the source term, and how many records CA24N's product then makes. Compiled, checked
against an account that shares no code with the program, and measured (doc/reports/REPORT-CA26M.md). Run by hand; the study's
check covers agda/clients/CA26M and agda/test/refused/CA26M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26m/run.py check'                 every request, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26m/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26m/run.py count'                 records that the compiled product makes (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26m/run.py fault'                 wrong criteria; the check must see them
    python3 agda/ca26m/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's and CA13B's, and how two ways are joined is CA24N's account.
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
    sys.exit(f"ca26m: {message}")


@dataclass(frozen=True)
class Request:
    what: str          # v, r, s or f
    query: str         # c, e, a, t, l, u or h
    p: int
    n: int
    before: str = "n"  # n, 0 or 1
    times: int = 1

    def text(self) -> str:
        return f"{self.what}{self.query}{self.before} {self.p} {self.n} {self.times}"


NAMES: Final = {"c": "captured", "e": "early", "a": "late", "t": "triangle", "l": "loose", "u": "under-suc", "h": "not-at-front"}

# ---------------------------------------------------------------------------------------------------------------------
# The account. It lists the ways of each tree from what the source means, and joins them. It doesn't search. A shared draw has the
# keys "n", and the own draws of the two fields "x" and "y".

Ways = list[tuple[tuple[tuple[tuple[str, int], bool], ...], int]]


def after_draw(ways: Ways, key: str) -> Ways:
    """A number up to the one that was found, drawn with its own keys after it"""
    return d.then(ways, key)


def under_one(ways: Ways, key: str) -> Ways:
    """`upTo (suc m)` for the m of `ways`: it chooses first whether to stop, and only then looks at m"""
    stops = [((((key, 0), False), *steps), m + 1) for steps, m in ways]
    goes_on = [((((key, 0), True), *steps, *(((key, i + 1), bit) for (_, i), bit in more)), v) for steps, m in ways for more, v in d.numbers(m, key)]
    return stops + goes_on


@cache
def both(query: str, p: int) -> tuple[Ways, Ways]:
    x = d.numbers(p, "n")
    match query:
        case "c":
            return after_draw(x, "x"), after_draw(x, "y")
        case "e":      # x + a number up to p
            return [((*s, *t), v + w) for s, v in x for t, w in d.numbers(p, "x")], after_draw(x, "y")
        case "a":      # a number up to p, + x
            return [((*s, *t), v + w) for s, v in d.numbers(p, "x") for t, w in x], after_draw(x, "y")
        case "t":
            return x, after_draw(x, "y")
        case "l":
            return d.numbers(p, "x"), after_draw(d.numbers(p, "bound"), "y")
        case "u":
            return [(s, v + 1) for s, v in after_draw(x, "x")], after_draw(x, "y")
        case "h":
            return under_one(x, "x"), under_one(x, "y")
    fail(f"no query {query}")


@dataclass(frozen=True)
class Account:
    status: str
    pairs: tuple[tuple[int, int], ...]
    successes: int
    records: int
    draws: int         # the ways through the shared draws that the fuel allows


@cache
def account(query: str, p: int, n: int, before: str) -> Account:
    first, second = both(query, p)
    past = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    theirs = d.reachable(second, past, n)
    pairs: list[tuple[int, int]] = []
    scopes: set[object] = set()
    draws: set[object] = set()
    successes = 0
    cut = False
    for steps, _ in first:                               # a way through the draws counts, whether or not the rest can be paid
        shared = tuple(step for step in steps if step[0][0] == "n")
        end = d.joined((shared, 0), past)
        if end is not None and len(end) - len(past) <= n:
            draws.add(shared)
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        own = tuple(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        successes += 1
        scopes.add(own[:max((k + 1 for k, (key, _) in enumerate(own) if key in theirs), default=0)])
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            if len(end) - len(past) > n:
                cut = True
            else:
                pairs.append((way[1], other[1]))
    return Account("cut" if cut else "exhausted", tuple(pairs), successes, len(scopes), len(draws))


# What the criterion says when the caller gives a plain number. By hand, from the source.
SAYS: Final = {"c": "first", "e": "first", "a": "unknown", "t": "only", "l": "first", "u": "unknown", "h": "unknown"}


def shared_come_first(query: str, p: int) -> bool:
    """Whether each way of the first field has its draws on keys of the second before all others"""
    first, second = both(query, p)
    theirs = {key for steps, _ in second for key, _ in steps}
    return all([key in theirs for key, _ in steps] == sorted((key in theirs for key, _ in steps), reverse=True) for steps, _ in first)


def expected(r: Request) -> str:
    if r.what == "v":
        plain = (r.times + 1) // 2                       # the other times nothing is known of the number
        said = {"first": 0, "only": 0, "unknown": r.times - plain}
        said[SAYS[r.query]] += plain
        return f"{said['first']} {said['only']} {said['unknown']} {plain if r.query == 'l' else 0}\n"
    a = account(r.query, r.p, r.n, r.before)
    if r.what == "r":
        return f"{a.records} {a.successes}\n"
    return f"{a.status} {r.times * len(a.pairs)} {r.times * sum(x for x, _ in a.pairs)} {r.times * sum(y for _, y in a.pairs)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca26m", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca26m"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "vcn 1 0 1": "1 0 0 0\n", "vcn 1 0 2": "1 0 1 0\n", "vtn 1 0 1": "0 1 0 0\n", "van 1 0 1": "0 0 1 0\n", "vln 1 0 3": "2 0 1 2\n", "vun 1 0 1": "0 0 1 0\n", "vhn 1 0 1": "0 0 1 0\n",
    "rcn 2 9 1": "3 6\n", "ren 2 9 1": "3 9\n", "ran 2 9 1": "9 9\n", "rtn 2 9 1": "3 3\n", "rln 2 9 1": "1 3\n", "rcn 2 2 1": "2 2\n", "rcn 2 3 1": "3 6\n", "rhn 2 9 1": "6 9\n", "run 2 9 1": "3 6\n",
    "rc0 2 9 1": "1 3\n", "rcn 2 0 1": "0 0\n", "scn 1 3 1": "exhausted 5 2 2\n", "fcn 1 3 2": "exhausted 10 4 4\n", "ftn 1 9 1": "exhausted 3 2 1\n", "stn 1 1 1": "cut 1 0 0\n",
    "xcn 1 3 1": "not a request\n", "sxn 1 3 1": "not a request\n", "scx 1 3 1": "not a request\n", "scn 1 3": "not a request\n"}


def small(whats: str) -> list[Request]:
    sizes = [(p, n) for p in range(4) for n in (*range(11), 14)]
    return [Request(w, q, p, n, before, 2 if w in "sf" else 1) for w in whats if w != "v" for p, n in sizes for q in NAMES for before in "n01"] \
        + [Request("v", q, 1, 0, times=k) for q in NAMES if "v" in whats for k in range(5)]


def wrong(program: Path, whats: str = "vrsf") -> list[str]:
    work = {r.text(): expected(r) for r in small(whats)} | {text: out for text, out in BY_HAND.items() if text[0] in whats + "x"}

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [x for x in pool.map(differs, work.items()) if x]


def check(program: Path) -> None:
    for q in NAMES:
        come_first = all(shared_come_first(q, p) for p in range(7))
        if SAYS[q] != "unknown" and not come_first:
            fail(f"the criterion speaks for {NAMES[q]}, where the shared draws don't come first")
        print(f"{NAMES[q]}: the criterion says {SAYS[q]}; the shared draws {'come first' if come_first else 'do not come first'} in every way, for p up to 6")
        for p, n in ((p, n) for p in range(7) for n in range(15)):
            a = account(q, p, n, "n")
            if SAYS[q] == "first" and a.records > max(a.draws, 1):
                fail(f"more records than ways through the shared draws: {q} {p} {n}")
    found = wrong(program)
    if found:
        fail(f"{len(found)} differ, first {found[0]}")
    print(f"compared: {len({r.text() for r in small('vrsf')} | set(BY_HAND))} requests, {len(BY_HAND)} of them with results written by hand; none differs", flush=True)


# Each replaces a line of the criterion in a copy of the sources. The proofs would refuse it, so the copy of the two modules ends
# where the proofs begin.
CUTS: Final = {"Order.agda": "-- What is said of values\n", "Forecast.agda": "-- What the criterion says about the value\n"}
FAULTS: Final = (
    ("nothing is changed but that the proofs are gone", "Order.agda", "only-own any m = nothing", "only-own any m = nothing", 0),
    ("the rest of a recursion may read shared keys", "Order.agda", "only-own any m = nothing", "only-own any m = m", 1),
    ("a number is called flat with choices under a constructor", "Order.agda", "flat-of (sucᵉ e)    ss = no-keys (whose-of e ss)", "flat-of (sucᵉ e)    ss = true", 1),
    ("no difference is made whether the first field draws on its own", "Forecast.agda", "of-leader (just _) false = shared-only", "of-leader (just _) false = shared-first", 1),
    ("every variable leads itself, flat or not", "Forecast.agda", "if-flat false x = nothing", "if-flat false x = just x", 1))


def fault(name: str, module: str, part: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        for file, end in CUTS.items():
            source = root / "clients" / "CA26M" / file
            text = source.read_text()
            if text.count(end) != 1:
                fail(f"the end of the criterion isn't there once: {end!r}")
            head = text[:text.index(end)]
            if file == module:
                if head.count(part) != 1:
                    fail(f"the part to change isn't there once: {part}")
                head = head.replace(part, instead)
            source.write_text(head)
        found = wrong(build(root), "v")                  # the trees aren't changed
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
MANY: Final = 200000
PLAN: Final = [
    *(R("v", q, 1, 0, times=k) for q in NAMES for k in (1, MANY)),       # the criterion alone, with CA21N's check
    *(R(w, q, p, 200, times=k) for q, p, k in (("c", 40, 4), ("e", 25, 4), ("a", 25, 4), ("t", 60, 10), ("l", 40, 4), ("u", 40, 4), ("h", 25, 4)) for w in "fs")]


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


# ---------------------------------------------------------------------------------------------------------------------
# Counting the records that the compiled product makes. `record-of` is CA24N's, and it runs when a record is first read.

def count(root: Path) -> None:
    program = build(root, "-fhpc")
    module = "CA24N.Reuse"
    mix = (root / "ca26m" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
    named = {int(m[1]): k for k, box in enumerate(boxes) if (m := re.fullmatch(r"TopLevelBox \[\"du_record'45'of_(\d+)\"\]", box))}
    if not named:
        fail("record-of isn't in the generated code")
    place = named[min(named)]                            # the others are the same function for one observer each, and call it
    print("program | p | fuel | the criterion says | ways through the shared draws | records made by the compiled product | successes of the first tree")
    for q, p, n in [(q, p, n) for q in NAMES for p, n in ((2, 1), (2, 2), (2, 3), (2, 9), (12, 99), (12, 8))]:
        with tempfile.TemporaryDirectory(dir=root) as name:
            r = Request("s", q, p, n)
            done = subprocess.run([str(program)], input=r.text() + "\n", cwd=name, capture_output=True, text=True, check=True)
            ticks = {m: [int(x) for x in xs.split(",")] for m, xs in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())}
        a = account(q, p, n, "n")
        made = ticks[module][place]
        if done.stdout != expected(r) or made != a.records:
            fail(f"'{r.text()}' prints {done.stdout!r} and makes {made} records; expected {expected(r)!r} and {a.records}")
        print(f"{NAMES[q]} | {p} | {n} | {SAYS[q]} | {a.draws} | {made} | {a.successes}")


def main() -> None:
    match sys.argv[1:]:
        case ["table", raw]:
            table_of(Path(raw))
            return
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, count, fault or table <raw.csv>")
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
            case ["measure", rounds, raw]:
                check(program)
                measure(program, int(rounds), Path(raw))


if __name__ == "__main__":
    main()
