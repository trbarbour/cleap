#!/usr/bin/env python3
"""Step CA25A: CA19F's user, CA20F's with the evidence of all draws, and the same with one key more, compiled, for small budgets
(doc/reports/REPORT-CA25A.md). What is printed is compared with an account in Python. Run by hand; the study's check covers the
Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25a/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25a/run.py record'    the same, but write agda/ca25a/recorded.txt
    python3 agda/ca25a/run.py budgets                                        the account alone: a lost verdict for each budget from 1 to 7

The account of a search is step CA18B's. The queries and the three lists of keys are written here once more. The keys have other
names than in Agda; only their order matters. No time is measured. Needs `agda` of the study's pin, and works on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca25a" / "recorded.txt"
MALFORMED: Final = ("lsq 1 1 1 1", "lsq 1 1 1 1 1 1", "xsq 1 1 1 1 1", "lxq 1 1 1 1 1", "lsx 1 1 1 1 1", "ls")
Key = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25a: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
pruning: Final = landed("ca18b", "replay.py")            # step CA18B's account of the pruned search


# ---------------------------------------------------------------------------------------------------------------------
# The queries

@dataclass(frozen=True)
class Query:
    name: str
    t: int
    n: int
    a: int
    budget: int
    fuel: int

    def text(self, way: str, demand: str) -> str:
        return f"{self.name}{way}{demand} {self.t} {self.n} {self.a} {self.budget} {self.fuel}"


def mostly(key: Key, n: int, a: int) -> pruning.Number:
    return pruning.Choice(key, pruning.Numeral(a), mostly((*key, True), n - 1, a)) if n else pruning.Numeral(0)


def nil_or(key: Key, a: int) -> pruning.Number:
    return pruning.Choice(key, pruning.Numeral(0), pruning.Numeral(a))


def weighed(x: pruning.Number, whole: pruning.Number) -> pruning.Number:
    """`weigh a (a + 1)`: two for each unit of the second argument, one more, and then `a`, which is read again."""
    match x:
        case pruning.Numeral(value):
            return pruning.More(2 * (value + 1) + 1, whole)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, weighed(off, whole), weighed(on, whole))
    fail("not a number of `upTo`")


def guard_of(q: Query) -> pruning.Guard:
    """The parameters have no choices, so they are left out of the numbers."""
    first, second, third = (False,), (True, False), (True, True)
    Var, Plus, up_to = pruning.Var, pruning.Plus, pruning.up_to

    def paid(*places: int) -> pruning.Sum:
        *some, last = map(Var, places)
        total = last
        for place in reversed(some):
            total = Plus(place, total)
        return total

    match q.name:
        case "l":
            x, y = mostly(first, q.n, q.a), nil_or(second, q.a)
            return pruning.Guard(paid(1, 1, 0), q.t, (x, y), (x, y))
        case "t":
            x, y = mostly(first, q.n, q.a), nil_or(second, q.a)
            return pruning.Guard(paid(1, 1, 0, 0), q.t, (x, y), (x, y))
        case "e":
            y, x = nil_or(first, q.a), mostly(second, q.n, q.a)
            return pruning.Guard(paid(0, 0, 1), q.t, (y, x), (x, y))
        case "u" | "h":
            w, y, x = nil_or(first, 0), nil_or(second, q.a), mostly(third, q.n, q.a)
            return pruning.Guard(paid(1, 1, 2), q.t, (w, y, x), (x, y if q.name == "u" else w))
        case "w" | "c":
            x, w, y = up_to(first, q.a), up_to(second, q.n), up_to(third, 1)
            return pruning.Guard(paid(0, 2, 2), q.t, (x, w, y), (x, y if q.name == "w" else w))
        case "d":
            x = up_to(first, q.n)
            y = weighed(x, x)
            return pruning.Guard(paid(1, 0), q.t, (x, y), (x, y))
    fail(f"no query {q.name}")


def once(met: Iterable[Key]) -> tuple[Key, ...]:
    """Each key at the place where it is met last."""
    return tuple(reversed(dict.fromkeys(reversed(tuple(met)))))


def lists(guard: pruning.Guard) -> dict[str, tuple[Key, ...]]:
    places = [i for i in pruning.items(guard.total) if i is not None]
    draws = once(k for number in guard.env for k in pruning.keys(number))
    of_sum = once(k for n, i in enumerate(places) if i not in places[n + 1:] for k in pruning.keys(guard.env[i]))
    return {"f": draws, "s": of_sum, "m": (*draws[:1], *(k for k in of_sum if k not in draws[:1]))}


# ---------------------------------------------------------------------------------------------------------------------
# What each way must print

WAYS: Final = {"f": "all draws (CA19F)", "s": "the sum's (CA20F)", "m": "one key more"}


@dataclass(frozen=True)
class Seen:
    verdict: str
    printed: dict[str, str]                              # by demand


def seen(q: Query) -> dict[str, Seen]:
    return seen_in(guard_of(q), q.budget, q.fuel)


def seen_in(guard: pruning.Guard, budget: int, fuel: int) -> dict[str, Seen]:
    keys = lists(guard)
    whole = pruning.go(guard, fuel, None)
    out = {}
    for way, some in keys.items():
        report = pruning.go(guard, fuel, pruning.Solver(some, budget))
        if report.found != whole.found:
            fail(f"{guard}: the accounts find different answers")
        # The evidence is that of all draws for every way.
        open_keys = (sum(k not in dict(skip.state) for k in keys["f"]) for skip in report.skips)
        verdict = "cut" if report.cut else "exhausted" if all(n <= skip.fuel for n, skip in zip(open_keys, report.skips, strict=True)) else "unknown"
        if verdict not in ("unknown", pruning.status(whole.cut)):
            fail(f"{guard}: the account's own verdict is wrong")
        said = verdict + (": too little fuel" if verdict == "unknown" and way != "f" else "")
        out[way] = Seen(verdict, {"q": said + "".join(f" ({x},{y})" for x, y in whole.found), "v": str(report.visits), "l": str(report.looked), "k": str(len(some))})
    return out


def grid() -> Iterator[Query]:
    for budget in range(7):
        for name in "lteuhwcd":
            for n in range(5):
                for a in (0,) if name == "d" else (0, 1, 2):
                    for t in range(4 * n + 5 if name == "d" else 7):
                        for fuel in range(5):
                            yield Query(name, t, n, a, budget, fuel)


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([program], input="\n".join(requests) + "\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"the program stops: {done.stderr[-1000:]}")
    return done.stdout.splitlines()


def compared(program: Path) -> Iterator[str]:
    queries = list(grid())
    accounts = [seen(q) for q in queries]
    pairs = [(q.text(way, demand), line) for q, ways in zip(queries, accounts, strict=True) for way, x in ways.items() for demand, line in x.printed.items()]
    for (request, want), got in zip(pairs, ask(program, [request for request, _ in pairs]), strict=True):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in ask(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests"
    yield f"refused: {len(MALFORMED)} malformed requests"
    yield "a verdict is lost if CA19F knows it and the other way doesn't; it is gained the other way round"
    yield "query | budget | asked | known by: " + " | ".join(WAYS.values()) + " | lost by CA20F: cut | exhausted | gained | lost with one key more | gained"
    rows: dict[tuple[str, int], Counter[str]] = {}
    for q, ways in zip(queries, accounts, strict=True):
        row = rows.setdefault((q.name, q.budget), Counter())
        old, new, safe = (ways[way].verdict for way in WAYS)
        row["asked"] += 1
        row.update(way for way in WAYS if ways[way].verdict != "unknown")
        row[f"lost {old}"] += old != "unknown" == new
        row["gained"] += old == "unknown" != new
        row["lost, safe"] += old != "unknown" == safe
        row["gained, safe"] += old == "unknown" != safe
    for (name, budget), row in sorted(rows.items(), key=lambda pair: ("lteuhwcd".index(pair[0][0]), pair[0][1])):
        yield " | ".join(map(str, (name, budget, *(row[what] for what in ("asked", *WAYS, "lost cut", "lost exhausted", "gained", "lost, safe", "gained, safe")))))
    yield "over all queries: nodes, constraints, keys"
    for way, what in WAYS.items():
        yield f"{what}: " + ", ".join(str(sum(int(ways[way].printed[demand]) for ways in accounts)) for demand in "vlk")


def budgets() -> None:
    """`late` with 2k - 2 choices for a budget of k: found by search, and the same family for each budget."""
    for k in range(1, 8):
        q = Query("t", 3, 1, 2, 1, 1) if k == 1 else Query("l", 1, 2 * k - 2, 2, k, 1)
        ways = seen(q)
        print(f"{q.text('s', 'q')}: " + ", ".join(f"{what} {ways[way].verdict}" for way, what in WAYS.items()))
        if [ways[way].verdict for way in "fsm"] != ["cut", "unknown", "cut"]:
            fail(f"no verdict is lost with a budget of {k}")
    # The other verdict. The first number is unused, and the second one is asked for its key again, below it.
    a, b, zero, one = (False,), (True,), pruning.Numeral(0), pruning.Numeral(1)
    unused, x = pruning.Choice(a, zero, zero), pruning.Choice(b, pruning.Choice(b, one, zero), zero)
    ways = seen_in(pruning.Guard(pruning.Plus(pruning.Var(1), pruning.Var(1)), 0, (unused, x), (zero, zero)), 1, 1)
    print("x + x = 0, budget 1, fuel 1: " + ", ".join(f"{what} {ways[way].verdict}" for way, what in WAYS.items()))
    if [ways[way].verdict for way in "fsm"] != ["exhausted", "unknown", "exhausted"]:
        fail("no verdict `exhausted` is lost")


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca25a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca25a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["budgets"]:
            return budgets()
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        report = "\n".join(compared(build(Path(name)))) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
