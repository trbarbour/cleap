#!/usr/bin/env python3
"""Step CA26N: records in scope that are given up when they get too large, compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA26N.md). Run by hand; the study's check covers
agda/clients/CA26N and agda/test/refused/CA26N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26n/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26n/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26n/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26n/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca26n/run.py table <raw.csv>                                            the summary, from the raw samples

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
    sys.exit(f"ca26n: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, a, s, b, g, n or B
    query: str         # l, c, t, e, r, d or b
    p: int
    n: int
    room: int          # of a record, in entries. Only `b` and `B` look at it.
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # s, 1, l, t or e
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.room} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. CA24N's lists the ways of each tree and joins them, and doesn't search. The entries are counted from the same lists:
# the successes that share a record are those with the same way up to their last decision on a key of the second tree.

@cache
def both(query: str, p: int) -> tuple[list[d.Way], list[d.Way]]:
    if query != "b":
        return d.both(query, p)
    return d.digits(p, "x", "common"), [(steps, 7 if value == 2 ** p - 1 else None) for steps, value in d.digits(p, "y")]


@cache
def account(query: str, p: int, n: int, before: str) -> tuple[str, list[d.Pair], tuple[tuple[int, int], ...]]:
    """The status, the pairs, and for each record that is used the number of its entries and the fuel it is made with"""
    first, second = both(query, p)
    past: dict[d.Step, bool] = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    theirs = d.reachable(second, past, n)
    found: list[d.Pair] = []
    scopes: dict[d.Steps, tuple[int, int]] = {}
    cut = False
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        own = tuple(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        last = max((k + 1 for k, (key, _) in enumerate(own) if key in theirs), default=0)
        scope, left = own[:last], n - last
        if scope not in scopes:
            known = past | {key: bit for key, bit in own[:last] if key in theirs}
            sizes = [len(end) - len(known) for other in second if other[1] is not None and (end := d.joined(other, known)) is not None]
            scopes[scope] = (sum(size <= left for size in sizes), left)
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            bits = list(end.values())[len(past):]
            if len(bits) > n:
                cut = True
            elif other[1] is not None:
                found.append((way[1], other[1], n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
    return "cut" if cut else "exhausted", found, tuple(scopes.values())


def expected(r: Request) -> str:
    if (r.demand == "t" and r.engine not in "fsb") or (r.demand == "e" and r.engine != "b"):
        return "not a request\n"
    how, found, records = account(r.query, r.p, r.n, r.before)
    match r.demand:
        case "e":
            return f"{sum(min(size, r.room) for size, _ in records)}\n" * r.times
        case "l":
            return ("".join(f"{x},{y} " for x, y, _, _ in found) + how + "\n") * r.times
        case "t":
            return ("".join(f"{x},{y}:{left}:{bits} " for x, y, left, bits in found) + how + "\n") * r.times
        case "1":
            how, found = "exhausted", found[:1]
    return f"{how} {r.times * len(found)} {r.times * sum(x for x, *_ in found)} {r.times * sum(y for _, y, *_ in found)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca26n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca26n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "benl 1 3 0 1": "0,0 0,1 1,0 1,1 2,2 2,3 3,2 3,3 exhausted\n", "bene 1 3 9 1": "4\n", "bene 1 3 1 2": "2\n2\n", "bene 1 3 0 1": "0\n", "brne 1 3 9 1": "8\n", "brne 1 3 1 1": "4\n",
    "bcnl 1 3 1 1": "1,1 1,0 0,1 0,0 0,0 exhausted\n", "bcne 1 3 9 1": "3\n", "bcne 1 3 1 1": "2\n", "bcnl 1 2 0 1": "0,0 cut\n", "bcne 1 0 9 1": "0\n", "bbnl 1 3 0 1": "0,7 1,7 2,7 3,7 exhausted\n",
    "bbne 1 3 9 1": "1\n", "bbne 1 2 9 1": "1\n", "bbnl 1 2 9 1": "cut\n", "ben1 1 3 0 2": "exhausted 2 0 0\n", "be1l 1 2 1 1": "2,2 2,3 3,2 3,3 exhausted\n", "be1e 1 2 1 1": "1\n",
    "bdnt 1 2 1 1": "1,0:0:00 1,1:0:10 0,0:0:01 0,1:0:11 exhausted\n",
    "sene 1 3 9 1": "not a request\n", "aent 1 3 9 1": "not a request\n", "Bent 1 3 9 1": "not a request\n", "Brnl 1 3 1 1": "0,0 0,1 1,2 1,3 2,0 2,1 3,2 3,3 exhausted\n", "Bcnl 1 2 0 1": "0,0 cut\n", "xens 1 3 9 1": "not a request\n", "bxns 1 3 9 1": "not a request\n", "bexs 1 3 9 1": "not a request\n", "bens 1 3 9": "not a request\n"}


ENGINES: Final = "fasbgnB"


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 4, 5, 6, 9)] + [(3, 5), (3, 7), (3, 9)]
    return [Request(e, q, p, n, room, before, demand, 2 if demand == "s" else 1) for p, n in sizes for q in "lcterdb" for before in "n01" for e in ENGINES
            for room in ((0, 1, 2, 3, 5, 99) if e in "bB" else (0,)) for demand in "s1l" + ("t" if e in "fsb" else "") + ("e" if e == "b" else "")]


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


# Each replaces a part of a copy of the sources: the module, the part and what is put there. The proofs would refuse the first two, so
# they are done in a copy of the module without its proofs.
PROGRAM: Final = "engine 'b' t u n l = just λ δ → Limited-pairs.in-scope l n δ t u\n"


def own(serve: str, record: str = "build (λ _ x → x) l n 0 [] (rel ++ δ) u") -> str:
    """The product again, for pairs, with other lines for a record that is given up and for how a record is made"""
    return f"""engine 'b' t u n l = just λ δ → go δ u n [] [] δ (record-for δ u n []) t
  where
  open import CA26N.Building
  open import CA20L.Priced using (select ; rows ; priced)
  open import CA22K.Tests using (distinct)
  open import CA13I.Keys using (known)
  open import CA24N.Reuse using (noted-down)
  record-for : Decisions → Tree Nat → Nat → Decisions → Built Nat
  record-for δ u n rel = {record}
  serve : Built Nat → Decisions → Decisions → Tree Nat → Nat → Nat → Pairs-found
  serve (fits _ r) δ ε u n a = select (λ m y → a , y) n r
  serve full       δ ε u n a = {serve}
  go : Decisions → Tree Nat → Nat → (own rel ε : Decisions) → Built Nat → Tree Nat → Pairs-found
  goC : Maybe Bool → Decisions → Tree Nat → Nat → (own rel ε : Decisions) → Built Nat → ID → Tree Nat → Tree Nat → Pairs-found
  below : Bool → Decisions → Tree Nat → Nat → ID → Bool → (own rel ε : Decisions) → Built Nat → Tree Nat → Pairs-found
  go δ u n own rel ε r (ret a)         = serve r δ ε u n a
  go δ u n own rel ε r (choice i t t′) = goC (decided i ε) δ u n own rel ε r i t t′
  go δ u n own rel ε r fail            = outcome [] exhausted
  goC (just false) δ u n       own rel ε r i t t′ = go δ u n own rel ε r t
  goC (just true)  δ u n       own rel ε r i t t′ = go δ u n own rel ε r t′
  goC nothing      δ u zero    own rel ε r i t t′ = outcome [] cut
  goC nothing      δ u (suc n) own rel ε r i t t′ = join (below (known i (distinct u)) δ u n i false own rel ε r t) (below (known i (distinct u)) δ u n i true own rel ε r t′)
  below true  δ u n i b own rel ε r t = go δ u n ((i , b) ∷ own) ((i , b) ∷ rel) ((i , b) ∷ ε) (record-for δ u n ((i , b) ∷ rel)) t
  below false δ u n i b own rel ε r t = go δ u n ((i , b) ∷ own) rel ((i , b) ∷ ε) r t
"""


SEARCH: Final = "walk (λ m o y → values m o (a , y)) n [] ε u"
FAULTS: Final = (
    ("nothing is changed but the place, so that the others count", own(SEARCH), 0),
    ("the search after a record that is given up starts from the caller's decisions", own(SEARCH.replace("ε u", "δ u")), 1),
    ("a record that is given up gives no pair", own("outcome [] exhausted"), 1),
    ("some pairs of a record that is given up are handed out before the search", own("join (outcome ((a , 0) ∷ []) exhausted) (" + SEARCH + ")"), 1),
    ("a record is made with the caller's decisions only", own(SEARCH, "build (λ _ x → x) l n 0 [] δ u"), 1))


def fault(name: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA26N" / "Program.agda"
        text = source.read_text()
        if text.count(PROGRAM) != 1:
            fail(f"the place to change isn't there once: {PROGRAM}")
        head, tail = text.split(PROGRAM)
        last = "engine _   t u n l = nothing\n"
        source.write_text(head + instead + tail)
        assert last in tail
        found = wrong(build(root), "b")            # the other engines aren't changed
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


BIG: Final = 1000000


def asking(query: str, p: int, n: int, rooms: tuple[int, ...], first: int, every: int) -> list[Request]:
    """The first pair as a stream, `first` times, and all pairs, `every` times"""
    return [R(e, query, p, n, room, demand=demand, times=times) for demand, times, engines, limited in (("1", first, "gn", "B"), ("s", every, "fas", "b"), ("s", every, "gn", "B"))
            for e, room in [(e, 0) for e in engines] + [(limited, room) for room in rooms]]


PLAN: Final = [
    *(R(e, "l", 40, 200, 0, demand="1") for e in "fas"),       # the first pair of an outcome costs as much as all
    *asking("l", 40, 200, (0, 100, 860, BIG), 40, 4),          # one record of 861 entries for all
    *asking("c", 40, 200, (0, 20, BIG), 40, 4),                # 41 records of 1 to 41 entries, each used often
    *asking("t", 60, 200, (0, 20, BIG), 40, 10),               # no record is used twice
    *asking("e", 5, 99, (0, 31, BIG), 40, 4),                  # 32 records of 32 entries, each used 32 times
    *asking("r", 5, 99, (0, 31, BIG), 40, 4),                  # 1,024 records of 32 entries, each used once
    *asking("b", 5, 99, (0, BIG), 40, 4)]                      # 32 records with one entry or none
MEMORY: Final = [R(e, q, p, n, room) for q, p, n in (("l", 40, 200), ("r", 5, 99)) for e, room in (("f", 0), ("a", 0), ("s", 0), ("b", 0), ("b", 100), ("b", BIG), ("g", 0), ("n", 0), ("B", BIG))]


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

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather", "walk", "select"), "CA23R.Streams": ("through",), "CA26N.Building": ("build", "entry")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca26n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [*asking("l", 12, 99, (0, 20, 90, 91), 1, 1), *asking("c", 12, 99, (0, 6, 13), 1, 1), *asking("t", 12, 99, (0, 6, 13), 1, 1), *asking("r", 3, 99, (0, 7, 8), 1, 1), *asking("b", 3, 99, (0, 1), 1, 1)]:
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
