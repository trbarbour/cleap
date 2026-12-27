#!/usr/bin/env python3
"""Step CA27N: records that serve again after another history, compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA27N.md). Run by hand; the study's check covers
agda/clients/CA27N and agda/test/refused/CA27N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27n/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27n/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27n/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27n/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca27n/run.py table <raw.csv>                                            the summary, from the raw samples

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
from itertools import product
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
    sys.exit(f"ca27n: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, a, s, k, h, v or r
    query: str         # l, c, t, e, r, d, o, u or z
    p: int
    n: int
    room: int          # of the store, in records. Only the last four look at it.
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # s, l, t or n
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.room} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. CA24N's lists the ways of each tree and joins them, and doesn't search. The names that are read under a history are those
# that its ways ask about, and a history is a dictionary, which has no order.

def orders(p: int) -> list[d.Way]:
    """The common keys in p + 1 orders, each behind its own start"""
    ways: list[d.Way] = []
    for turn in range(p + 1):
        start = (*((("x", i), True) for i in range(turn)), *(((("x", turn), False),) if turn < p else ()))
        keys = [("common", (turn + i) % p) for i in range(p)]
        ways += [((*start, *zip(keys, bits)), sum(bit << (p - 1 - i) for i, bit in enumerate(bits))) for bits in product((False, True), repeat=p)]
    return ways


def up_to_first(p: int) -> list[d.Way]:
    return [((*((("common", i), False) for i in range(j)), *(((("common", j), True),) if j < p else ()), *steps), (j << p) + v) for j in range(p, -1, -1) for steps, v in d.digits(p, "y")]


@cache
def both(query: str, p: int) -> tuple[list[d.Way], list[d.Way]]:
    match query:
        case "o":
            return orders(p), d.digits(p, "common", "y")
        case "u":
            return d.digits(p, "common"), up_to_first(p)
        case "z":
            return [((("start", False),), 0), *(((("start", True), *steps), v) for steps, v in d.digits(p, "common"))], d.digits(p, "common", "y")
    return d.both(query, p)


@cache
def account(query: str, p: int, n: int, before: str) -> tuple[str, list[d.Pair], list[tuple[int, dict[d.Step, bool]]]]:
    """The status, the pairs, and for each success of the first tree the fuel it has left and its history"""
    first, second = both(query, p)
    past: dict[d.Step, bool] = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    found: list[d.Pair] = []
    successes: list[tuple[int, dict[d.Step, bool]]] = []
    cut = False
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        left = n - (len(after) - len(past))
        if left < 0:
            cut = True
            continue
        successes.append((left, after))
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            bits = list(end.values())[len(past):]
            if len(bits) > n:
                cut = True
            else:
                found.append((way[1], other[1], n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
    return "cut" if cut else "exhausted", found, successes


def stored(r: Request) -> int:
    """How many records are there at the end"""
    first, second = both(r.query, r.p)
    past: dict[d.Step, bool] = {} if r.before == "n" or not first[0][0] else {first[0][0][0][0]: r.before == "1"}
    theirs = d.reachable(second, past, r.n)
    store: list[tuple[int, dict[d.Step, bool | None], list[tuple[d.Step, bool]]]] = []
    for left, history in account(r.query, r.p, r.n, r.before)[2]:
        noted = [(key, bit) for key, bit in list(history.items())[len(past):] if key in theirs]
        if any(left <= limit and (noted == notes if r.engine == "k" else all(history.get(key) == bit for key, bit in read.items())) for limit, read, notes in store):
            continue
        names = theirs if r.engine in "hv" else d.reachable(second, history, left)
        store = [(left, {key: history.get(key) for key in names}, noted), *store][:r.room]
    return len(store)


def expected(r: Request) -> str:
    if (r.demand == "t" and r.engine == "a") or (r.demand == "n" and r.engine not in "khvr"):
        return "not a request\n"
    how, found, _ = account(r.query, r.p, r.n, r.before)
    match r.demand:
        case "n":
            return f"{stored(r)}\n" * r.times
        case "l":
            return ("".join(f"{x},{y} " for x, y, _, _ in found) + how + "\n") * r.times
        case "t":
            return ("".join(f"{x},{y}:{left}:{bits} " for x, y, left, bits in found) + how + "\n") * r.times
    return f"{how} {r.times * len(found)} {r.times * sum(x for x, *_ in found)} {r.times * sum(y for _, y, *_ in found)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca27n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca27n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    # Two common keys in three orders, 12 successes. The histories differ in four ways on the keys that the second
    # tree reads. As lists there are eight, because the third order is the first one again.
    "rons 2 20 99 1": "exhausted 48 72 360\n", "ronn 2 20 99 1": "4\n", "vonn 2 20 99 1": "4\n", "honn 2 20 99 1": "4\n", "konn 2 20 99 1": "8\n", "ronn 2 20 3 1": "3\n", "ronn 2 20 0 1": "0\n",
    # Four successes. Only the first key is read if it is `true`.
    "runn 2 9 99 1": "3\n", "vunn 2 9 99 1": "4\n", "hunn 2 9 99 1": "4\n", "kunn 2 9 99 1": "4\n", "runn 2 9 99 2": "3\n3\n", "runl 1 9 9 1": "0,2 0,3 1,0 1,1 exhausted\n",
    "rznn 1 9 99 1": "3\n", "rznl 1 9 99 1": "0,0 0,1 0,2 0,3 0,0 0,1 1,2 1,3 exhausted\n", "rlnn 2 20 99 1": "1\n", "vlnn 2 20 99 1": "1\n", "rtnn 2 20 99 1": "3\n", "rdnn 2 9 99 1": "2\n", "renl 1 3 1 1": "0,0 0,1 1,0 1,1 2,2 2,3 3,2 3,3 exhausted\n", "rcnl 1 2 9 1": "0,0 cut\n",
    "rdnt 1 2 1 1": "1,0:0:00 1,1:0:10 0,0:0:01 0,1:0:11 exhausted\n",
    "sonn 1 3 9 1": "not a request\n", "aont 1 3 9 1": "not a request\n", "xons 1 3 9 1": "not a request\n", "rxns 1 3 9 1": "not a request\n", "roxs 1 3 9 1": "not a request\n", "rons 1 3 9": "not a request\n"}


ENGINES: Final = "faskhvr"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 4, 5, 6, 9)] + [(3, 5), (3, 7), (3, 9)]
    return [Request(e, q, p, n, room, before, demand, 2 if demand == "s" else 1) for p, n in sizes for q in "lcterdouz" for before in "n01" for e in ENGINES
            for room in ((0, 1, 2, 5, 999) if e in "khvr" else (0,)) for demand in "sl" + ("t" if e != "a" else "") + ("n" if e in "khvr" else "")]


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


# Each replaces a part of a copy of the sources. The proofs would refuse all of them, so the copy has postulates in the place of the
# proofs that the program refers to, and none of the others: the module, where a part starts, where it ends, and what is put there.
LINE: Final = "-" * 72 + "\n"
CHANGED: Final = (
    ("Reads", "all-known : ", LINE + "-- Which names must", ""),
    ("Reads", "as-read-enough : ", "", """postulate
  as-read-enough : (f : Decisions → B → X) (u : Tree B) → Sufficient f u (as-read u)
  all-enough : (u : Tree B) (ks : List ID) (all : (i : ID) → i occurs-in u → known i ks ≡ true) (f : Decisions → B → X) → Sufficient f u (λ _ _ → ks)
"""),
    ("Again", "private\n  both-true", LINE + "-- Three keys", """postulate
  both-true : (c : Bool) {d : Bool} → (c && d) ≡ true → (c ≡ true) × (d ≡ true)
  same-equal : (m k : Maybe Bool) → same m k ≡ true → m ≡ k
  agrees-right : (ks : List ID) (ε₁ ε₂ : Decisions) → agrees (answers-on ks ε₁) ε₂ ≡ true → All (Alike ε₁ ε₂) ks

"""),
    ("Again", "  -- It is the ordinary walk", LINE + "-- Pairs, and", "\n"),
    ("Again", "  private\n    v = trimmed", "", ""))
FAULTS: Final = (
    ("nothing is changed, only the proofs are gone", "Again", "", "", 0),
    ("a record serves whatever fuel is left", "Again", "less-fuel n m && passes k σ", "passes k σ", 1),
    ("a record serves only the same fuel", "Again", "less-fuel n m && passes k σ", "less-fuel n m && (less-fuel m n && passes k σ)", 1),
    ("a name that isn't decided is no part of the key", "Again", "same nothing      (just _)     = false", "same nothing      (just _)     = true", 1),
    ("the name that was read first is left out", "Reads", "as-read u n ε = meets n [] ε u []", "as-read u n ε = rest (meets n [] ε u [])\n  where\n  rest : List ID → List ID\n  rest []           = []\n  rest (_ ∷ [])     = []\n  rest (k ∷ j ∷ ks) = k ∷ rest (j ∷ ks)", 1),
    ("the names are forgotten where a decided one closes a side", "Reads", "meetsC (just true)  n       own ε i l r ks = meets n own ε r ks", "meetsC (just true)  n       own ε i l r ks = meets n own ε r []", 1),
    ("the pairs carry the decisions of the success that the record was made for", "Again", "gather f n 0 [] σ u) λ r", "gather f n 0 own σ u) λ r", 1))


def fault(name: str, module: str, part: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        for other in ("Reads", "Again", "Controls", "Program"):
            source = root / "clients" / "CA27N" / f"{other}.agda"
            source.write_text(source.read_text().replace("--safe ", ""))
        for other, start, end, put in CHANGED:
            source = root / "clients" / "CA27N" / f"{other}.agda"
            text = source.read_text()
            if text.count(start) != 1 or (end and text.count(end) != 1):
                fail(f"the proofs of {other} aren't where they are expected: {start!r}")
            source.write_text(text[:text.index(start)] + put + (text[text.index(end):] if end else ""))
        source = root / "clients" / "CA27N" / f"{module}.agda"
        text = source.read_text()
        if part and text.count(part) != 1:
            fail(f"the place to change isn't there once: {part}")
        source.write_text(text.replace(part, instead) if part else text)
        found = wrong(build(root), "r")            # the engines `f` to `k` aren't changed, and `v` differs in the names only
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


BIG: Final = 1000000


def asking(query: str, p: int, n: int, rooms: tuple[int, ...], times: int) -> list[Request]:
    return [*(R(e, query, p, n, 0, times=times) for e in "fas"), *(R(e, query, p, n, room, times=times) for room in rooms for e in "khvr")]


PLAN: Final = [
    *asking("o", 6, 99, (0, 1, 64, BIG), 1),      # 448 successes, 64 histories in 7 orders
    *asking("u", 7, 99, (0, 7, BIG), 2),          # 128 successes, the second tree reads 1 to 7 of 7 common keys
    *asking("c", 40, 200, (0, 1, BIG), 2),        # 861 successes with 41 histories
    *asking("l", 40, 200, (0, BIG), 4),           # nothing is shared, one record for all
    *asking("e", 5, 99, (0, BIG), 4),             # 1,024 successes, 32 histories, one after the other
    *asking("r", 5, 99, (0, 1, BIG), 4),          # the same, each time all of them in turn
    *asking("t", 60, 200, (0, 1, BIG), 10),       # no record serves twice
    *asking("d", 8, 99, (0, BIG), 10)]            # nothing is shared, and each success has more fuel left than the last one
MEMORY: Final = [r for query, p, n in (("o", 6, 99), ("t", 60, 200), ("u", 7, 99)) for r in asking(query, p, n, (0, 1, BIG), 1)]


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

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather", "walk", "select"), "CA27N.Reads": ("meets", "add"), "CA27N.Short": ("before",), "CA27N.Again": ("same", "same-list", "look")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca27n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [*asking("o", 4, 99, (0, BIG), 1), *asking("u", 5, 99, (0, BIG), 1), *asking("c", 12, 99, (0, BIG), 1), *asking("l", 12, 99, (0, BIG), 1), *asking("r", 3, 99, (0, BIG), 1), *asking("t", 12, 99, (0, BIG), 1), *asking("d", 6, 99, (0, BIG), 1)]:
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
