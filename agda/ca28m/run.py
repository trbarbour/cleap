#!/usr/bin/env python3
"""Step CA28M: records in scope, with one budget for all work of making them. Compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA28M.md). Run by hand; the study's check covers
agda/clients/CA28M and agda/test/refused/CA28M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28m/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28m/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28m/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28m/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28m/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca28m/run.py paid                                                       what the account says of the measured requests
    python3 agda/ca28m/run.py table <raw.csv>                                            the summary, from the raw samples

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
    sys.exit(f"ca28m: {message}")


BIG: Final = 1000000000


@dataclass(frozen=True)
class Request:
    engine: str        # g, a, s or b
    query: str         # l, c, t, e, r, d, x, y or o
    more: str          # c, r or f
    p: int
    n: int
    j: int = BIG       # the client goes on only from first numbers up to this one
    budget: int = 0    # in visits. Only `b` looks at it.
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # 1, s, l, t or e
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.more}{self.before}{self.demand} {self.p} {self.n} {self.j} {self.budget} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. CA24N's lists the ways of each tree. They are joined here, without a search. A node of a tree is what the ways through it
# have in common, so the nodes that a walk visits are counted as different beginnings of ways.

Step = tuple[object, bool]
Way = tuple[tuple[Step, ...], int | None]


@cache
def both(query: str, p: int) -> tuple[list[Way], list[Way]]:
    if query == "x":
        return d.digits(p, "x", "common"), [(steps, None) for steps, _ in d.digits(p, "common", "y")]
    if query == "y":
        return d.digits(p, "x"), [(steps, None) for steps, _ in d.digits(p, "y")]
    if query == "o":
        return woven(p), d.digits(p, "common", "y")
    return d.both(query, p)


def woven(p: int) -> list[Way]:
    """2p keys of its own in a row. Each even one can end the way, and each odd one leads to the common keys."""
    ways: list[Way] = []
    past: tuple[Step, ...] = ()
    for k in range(0, 2 * p, 2):
        ways.append(((*past, (("x", k), False)), k))
        ways += [((*past, (("x", k), True), (("x", k + 1), False), *steps), (k + 1) * 2 ** p + value) for steps, value in d.digits(p, "common")]
        past = (*past, (("x", k), True), (("x", k + 1), True))
    return [*ways, (past, 2 * p)]


def nodes(ways: list[Way], past: dict[object, bool], fuel: int) -> set[tuple[Step, ...]]:
    """Every node that a walk from these decisions with this fuel comes to"""
    seen: set[tuple[Step, ...]] = set()
    for steps, _ in ways:
        now = dict(past)
        for k in range(len(steps) + 1):
            seen.add(steps[:k])
            if k == len(steps):
                break
            key, bit = steps[k]
            if now.setdefault(key, bit) != bit or len(now) - len(past) > fuel:
                break
    return seen


@dataclass(frozen=True)
class Account:
    status: str
    pairs: tuple[tuple[int, int, int, str], ...]     # the two numbers, the spare fuel, and the bits, the latest first
    keys: int                                        # visits to find the keys, if there is a second success
    records: tuple[int, ...]                         # visits for each record that is needed, in order
    successes: int


@cache
def account(query: str, p: int, n: int, before: str) -> Account:
    first, second = both(query, p)
    past: dict[object, bool] = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    reached = nodes(second, past, n)
    theirs = {steps[len(node)][0] for steps, _ in second for node in (steps[:k] for k in range(len(steps))) if node in reached}
    pairs: list[tuple[int, int, int, str]] = []
    scopes: dict[object, int] = {}
    successes = 0
    cut = False
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        own = tuple(after.items())[len(past):]
        if len(own) > n:
            cut = True
            continue
        if way[1] is None:
            continue
        successes += 1
        if successes > 1:
            last = max((k + 1 for k, (key, _) in enumerate(own) if key in theirs), default=0)
            if own[:last] not in scopes:
                scopes[own[:last]] = len(nodes(second, past | {key: bit for key, bit in own[:last] if key in theirs}, n - last))
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            bits = list(end.values())[len(past):]
            if len(bits) > n:
                cut = True
            elif other[1] is not None:
                pairs.append((way[1], other[1], n - len(bits), "".join(str(int(bit)) for bit in reversed(bits))))
    return Account("cut" if cut else "exhausted", tuple(pairs), len(reached) if successes > 1 else 0, tuple(scopes.values()), successes)


def payments(a: Account, budget: int) -> list[tuple[str, int]]:
    """Each in turn as long as the budget lasts. The first one that is too dear takes all that is left, and is the last."""
    paid: list[tuple[str, int]] = []
    for name, price in ([("k", a.keys)] if a.successes > 1 else []) + [("r", x) for x in a.records]:
        if price > budget:
            return [*paid, ("x", budget)]
        paid.append((name, price))
        budget -= price
    return paid


@cache
def answers(query: str, more: str, p: int, n: int, j: int, before: str) -> tuple[str, list[tuple[int, int]]]:
    """A coin takes one more unit, and a pair that is searched again under its own decisions is found once, without a cost."""
    a = account(query, p, n, before)
    how = a.status
    found: list[tuple[int, int]] = []
    for x, y, left, _ in a.pairs:
        if x > j or more == "f":
            continue
        if more == "r":
            found.append((2 * x, 2 * y))
        elif left:
            found += [(x + y, 0), (x + y, 1)]
        else:
            how = "cut"
    return how, found


def expected(r: Request) -> str:
    a = account(r.query, r.p, r.n, r.before)
    if r.demand == "e":
        return ("".join(f"{name}{price} " for name, price in payments(a, r.budget)) + "\n") * r.times if r.engine == "b" else "not a request\n"
    if r.demand == "t":
        caller = "1" + (r.before if r.before != "n" and both(r.query, r.p)[0][0][0] else "")
        return ("".join(f"{x},{y}:{left}:{bits}{caller} " for x, y, left, bits in a.pairs) + a.status + "\n") * r.times if r.engine != "g" else "not a request\n"
    how, found = answers(r.query, r.more, r.p, r.n, r.j, r.before)
    match r.demand:
        case "l":
            return ("".join(f"{x},{y} " for x, y in found) + how + "\n") * r.times
        case "1":
            how, found = "exhausted", found[:1]
    return f"{how} {r.times * len(found)} {r.times * sum(x for x, _ in found)} {r.times * sum(y for _, y in found)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca28m", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca28m"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "blcnl 1 3 1 99 1": "1,0 1,1 0,0 0,1 cut\n", "blcnl 1 3 1 0 1": "1,0 1,1 0,0 0,1 cut\n", "bcrnl 1 3 1 4 1": "2,2 2,0 0,2 0,0 0,0 exhausted\n", "bcfnl 1 2 1 5 1": "cut\n", "bcfnl 1 3 1 5 1": "exhausted\n",
    "berne 1 3 9 99 1": "k7 r4 r4 \n", "berne 1 3 9 14 1": "k7 r4 x3 \n", "berne 1 3 9 6 1": "x6 \n", "berne 1 3 9 7 2": "k7 x0 \nk7 x0 \n", "berne 1 3 9 0 1": "x0 \n",
    "brrne 1 3 9 99 1": "k7 r4 r4 r4 \n", "bxfne 1 3 9 99 1": "k7 r4 r4 r4 \n", "bxfne 1 3 9 12 1": "k7 r4 x1 \n", "byfne 1 3 9 99 1": "k3 r3 \n", "byfne 1 3 9 5 1": "k3 x2 \n", "byfne 2 5 9 99 1": "k7 r7 \n",
    "byfnl 1 3 9 99 1": "exhausted\n", "byfnl 1 1 9 99 1": "cut\n", "bycne 0 3 9 99 1": "\n", "bocne 1 9 9 99 1": "k7 r4 r4 r7 \n", "borne 2 9 9 999 1": "k31 r9 r9 r9 r9 r31 r9 r9 r9 r9 \n",
    "brcnt 1 3 1 11 1": "0,0:0:0001 0,1:0:1001 1,2:0:0101 1,3:0:1101 2,0:0:0011 2,1:0:1011 3,2:0:0111 3,3:0:1111 exhausted\n",
    "gernt 1 3 1 1 1": "not a request\n", "aerne 1 3 1 1 1": "not a request\n", "xerns 1 3 1 1 1": "not a request\n", "bzrns 1 3 1 1 1": "not a request\n", "bexns 1 3 1 1 1": "not a request\n", "berxs 1 3 1 1 1": "not a request\n", "berns 1 3 1 1": "not a request\n"}


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 4, 9)] + [(3, 9)]
    asked = [("c", 99, "l"), ("c", None, "l"), ("r", 99, "s"), ("f", 99, "l"), ("c", 99, "1"), ("c", 0, "t"), ("c", 0, "e")]
    return [Request(e, q, more, p, n, p // 2 if j is None else j, budget, before, demand, 2 if demand == "s" else 1) for p, n in sizes for q in "lcterdxyo" for before in "n01" for e in "gasb"
            for budget in ((0, 1, 4, 9, 20, 999) if e == "b" else (0,)) for more, j, demand in asked if e == "b" or demand != "e"]


def wrong(program: Path, only: str = "") -> list[str]:
    work = {r.text(): expected(r) for r in small() if not only or (r.engine == only and r.before == "n")} | BY_HAND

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


# Each replaces a part of a copy of the sources. The proofs would refuse them, so the copy of the two modules ends where the proofs
# begin.
ENDS: Final = {"Work.agda": "------------------------------------------------------------------------\n-- What a budget buys", "Client.agda": "------------------------------------------------------------------------\n-- 1. The whole of all payments"}
MADE: Final = "yield (spent a-record (w - left)) (from-record v ks left r x p next)"
GONE: Final = "bought-record v ks w x p next nothing           = yield (spent nothing-more w) (ordinarily x used-up p next)"
BACK: Final = "leave i before (ready v ks w r) = ready v ks w (if-known (known i ks) (in-scope-of before) r)"
FAULTS: Final = (
    ("nothing is changed but that the proofs are gone", "Client.agda", MADE, MADE, 0),
    ("the purse isn't lighter after a record", "Client.agda", MADE, MADE.replace("ks left r", "ks w r"), 1),
    ("work that is thrown away isn't taken from the purse", "Client.agda", GONE, GONE.replace("used-up", "(ready v ks w nothing)"), 1),
    ("a failure costs nothing", "Work.agda", "gather-within f (suc w) n k own δ fail           = just (priced [] k , w)", "gather-within f (suc w) n k own δ fail           = just (priced [] k , suc w)", 1),
    ("a record is still used after its scope", "Client.agda", BACK, "leave i before (ready v ks w r) = ready v ks w r", 1),
    ("the outer record is forgotten in an inner scope", "Client.agda", BACK, BACK.replace("(in-scope-of before)", "nothing"), 1),
    ("after the budget the search starts from the caller's decisions", "Client.agda", GONE, GONE.replace("ordinarily x", "ordinarily (trace (Trace.value x) [] (Trace.spare x))"), 1),
    ("a record is made with the fuel of the success that needs it", "Client.agda", "w (begun ks (made x) (Trace.spare x)) 0 []", "w (Trace.spare x) 0 []", 1))


def fault(name: str, module: str, part: str, instead: str, least: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        for file, end in ENDS.items():
            source = root / "clients" / "CA28M" / file
            text = source.read_text()
            if text.count(end) != 1:
                fail(f"the place where the proofs begin isn't there once: {end!r}")
            text = text[:text.index(end)]
            if file == module:
                if text.count(part) != 1:
                    fail(f"the part to change isn't there once: {part}")
                text = text.replace(part, instead)
            source.write_text(text)
        found = wrong(build(root), "b")            # the other engines aren't changed
    if (len(found) >= 1) != (least >= 1):
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


def whole_price(query: str, p: int, n: int) -> int:
    a = account(query, p, n, "n")
    return a.keys + sum(a.records)


def asking(query: str, more: str, p: int, n: int, times: int, j: int = BIG, demand: str = "s") -> list[Request]:
    """The search, CA25P's client, and this one with a budget for everything, one visit too few, half of it, a tenth of it, and nothing"""
    price = whole_price(query, p, n)
    return [R(e, query, more, p, n, j, budget, demand=demand, times=times) for e, budget in (("a", 0), ("s", 0), ("b", BIG), ("b", price - 1), ("b", price // 2), ("b", price // 10), ("b", 0))]


PLAN: Final = [
    R("a", "c", "c", 0, 0),                                                # hardly more than the start of the program
    *asking("c", "c", 40, 200, 2), *asking("c", "f", 40, 200, 2),          # 41 records, each used often; the client goes on, or always fails
    *asking("c", "c", 40, 200, 2, 0, "1"),                                 # it goes on from the last first numbers only: the first answer
    *asking("l", "c", 40, 200, 2), *asking("l", "f", 40, 200, 2),          # one record for all
    *asking("t", "f", 60, 200, 4),                                         # no record serves twice, and all pairs fail
    *asking("r", "f", 5, 99, 1),                                           # the same, with the shared keys at the end
    *asking("x", "f", 5, 99, 1),                                           # 1,024 records without an answer, each used once
    *asking("y", "f", 7, 99, 4)]                                           # one record without an answer, for 127 successes
MEMORY: Final = [r for q, more, p, n in (("c", "c", 40, 200), ("l", "c", 40, 200), ("y", "f", 7, 99)) for r in asking(q, more, p, n, 1) if r.budget != whole_price(q, p, n) // 10]


def paid() -> None:
    print("request | budget | successes | visits for the keys | records | visits for them | dearest | thrown away | all")
    for r in PLAN:
        if r.engine == "b" and r.demand == "s":
            a = account(r.query, r.p, r.n, "n")
            done = payments(a, r.budget)
            of = {name: [price for x, price in done if x == name] for name in "krx"}
            print(f"{r.query}{r.more} {r.p} {r.n} | {'enough' if r.budget == BIG else r.budget} | {a.successes} | {sum(of['k'])} | {len(of['r'])} | {sum(of['r'])} | {max(of['r'], default=0)} | {sum(of['x'])} | {sum(price for _, price in done)}")


def measure(program: Path, samples: int, raw: Path, plan: list[Request]) -> None:
    wanted = {r: expected(r) for r in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in plan if turn % 2 else reversed(plan):
                sample = f.run(program, r.text())
                if sample is None or sample.output != wanted[r]:
                    fail(f"'{r.text()}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {wanted[r]!r}")
                if turn:
                    table.writerow([turn, r.text(), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured: {len(plan)} requests, one warm-up and {samples} rounds, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | elapsed ms, median (range) | allocated MB")
    for request, rows in ((r.text(), groups[r.text()]) for r in PLAN if r.text() in groups):
        print(f"{request} | {b.spread([1000 * float(row['elapsed s']) for row in rows])} | {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def memory(program: Path) -> None:
    print("request | resident MiB, default flags | live MB, sampled | collections in that run")
    for r in MEMORY:
        resident, _ = b.peak(program, r.text(), expected(r))
        _, seen = b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        print(f"{r.text()} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Counting calls in the compiled program

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather",), "CA22K.Condition": ("trimmed",), "CA28M.Work": ("survey", "gather-within"), "CA13I.Keys": ("known",), "CA23R.Streams": ("through",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca28m" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [r for q, more, p in (("c", "f", 12), ("l", "f", 12), ("t", "f", 12), ("x", "f", 3), ("y", "f", 5)) for r in asking(q, more, p, 99, 1)]:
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
        case ["paid"]:
            paid()
            return
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "memory" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault, paid or table <raw.csv>")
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
                measure(program, int(rounds), Path(raw), PLAN)


if __name__ == "__main__":
    main()
