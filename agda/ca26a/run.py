#!/usr/bin/env python3
"""Step CA26A: the shorter key list for the solver with either evidence, compiled, against an account in Python
(doc/reports/REPORT-CA26A.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26a/run.py check'     the comparison, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26a/run.py record'    the same, but write agda/ca26a/recorded.txt
    python3 agda/ca26a/run.py example                                        the account alone, for the review's example

The account of a pruned search is step CA18B's. The settled outcome comes from a second search, written here, that knows no hints and
no solver. The queries and the lists of keys are written here once more, with other names for the keys; only their order matters. No
time is measured. Needs `agda` of the study's pin, and works on a copy.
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
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca26a" / "recorded.txt"
MALFORMED: Final = ("b 1 1 1 1", "b 1 1 1 1 1 1", "w 1 1 1 1 1", "x 1 1 1 1 1", "b1 1 1 1 1", "b 1 1 x 1 1", "b")
Key = tuple[bool, ...]
Letter = Literal["c", "e", "u"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26a: {message}")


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
# The queries. The parameters have no choices, so they are left out of the numbers.

@dataclass(frozen=True)
class Query:
    name: str
    arguments: tuple[int, ...]
    budget: int
    fuel: int

    def __str__(self) -> str:
        return " ".join(map(str, (self.name, *self.arguments, self.budget, self.fuel)))


def descend(key: Key, n: int, a: int) -> pruning.Number:
    return pruning.Choice(key, pruning.Numeral(a), descend((*key, True), n - 1, a)) if n else pruning.Numeral(0)


def guard_of(q: Query) -> pruning.Guard:
    first, second, third = (False,), (True, False), (True, True)
    Var, Plus = pruning.Var, pruning.Plus
    match q.name, q.arguments:
        case "b", (t, n, a):
            x, y = descend(first, n, a), pruning.Choice(second, pruning.Numeral(0), pruning.Numeral(a))
            return pruning.Guard(Plus(Var(1), Plus(Var(1), Var(0))), t, (x, y), (x, y))
        case "w", (t, u, b, c):
            x, w, y = pruning.up_to(first, b), pruning.up_to(second, u), pruning.up_to(third, c)
            return pruning.Guard(Plus(Var(0), Plus(Var(2), Var(2))), t, (x, w, y), (x, y))
    fail(f"no query {q}")


def once(met: Iterable[Key]) -> tuple[Key, ...]:
    """Each key at the place where it is met last."""
    return tuple(reversed(dict.fromkeys(reversed(tuple(met)))))


def lists(guard: pruning.Guard) -> tuple[tuple[Key, ...], tuple[Key, ...]]:
    """The keys of all draws, and those of the sum, each number at the last place where the sum reads it."""
    places = [i for i in pruning.items(guard.total) if i is not None]
    draws = once(k for number in guard.env for k in pruning.keys(number))
    return draws, once(k for n, i in enumerate(places) if i not in places[n + 1:] for k in pruning.keys(guard.env[i]))


# ---------------------------------------------------------------------------------------------------------------------
# The two accounts

@dataclass(frozen=True)
class Plain:
    found: tuple[tuple[int, int], ...]
    cut: bool


def plain(guard: pruning.Guard, fuel: int) -> Plain:
    """All ways within the fuel. First the numbers of the sum are read from left to right, all of them even if too much is paid
    already, and then the pair, where the sum is the target."""
    order = [i for i in pruning.items(guard.total) if i is not None]
    found: list[tuple[int, int]] = []
    cut = False

    def read(numbers: tuple[pruning.Number, ...], values: tuple[int, ...], decided: dict[Key, bool]) -> None:
        nonlocal cut
        if len(values) == len(order) and sum(values) != guard.target:
            return
        if len(values) == len(numbers):
            found.append((values[-2], values[-1]))
            return
        a = numbers[len(values)]
        while isinstance(a, pruning.Choice):
            if a.key not in decided:
                if len(decided) == fuel:
                    cut = True
                    return
                for bit in (False, True):
                    read(numbers, values, {**decided, a.key: bit})
                return
            a = a.on if decided[a.key] else a.off
        assert isinstance(a, pruning.Numeral)
        read(numbers, (*values, a.value), decided)
    read((*(guard.env[i] for i in order), *guard.pair), (), {})
    return Plain(tuple(found), cut)


@dataclass(frozen=True)
class Seen:
    """What the account says of the solver with one list."""
    by: dict[str, Letter]                                # by the evidence: all draws, or the sum's keys
    nodes: int
    skips: tuple[pruning.Skip, ...]


def seen(guard: pruning.Guard, fuel: int, budget: int, keys: tuple[Key, ...], whole: Plain) -> Seen:
    report = pruning.go(guard, fuel, pruning.Solver(keys, budget))
    if tuple(report.found) != whole.found:
        fail(f"{guard}: the accounts find different answers")

    def verdict(counted: tuple[Key, ...]) -> Letter:
        if report.cut:
            return "c"
        return "e" if all(sum(k not in dict(s.state) for k in counted) <= s.fuel for s in report.skips) else "u"
    draws, of_sum = lists(guard)
    by = {"all draws": verdict(draws), "the sum's": verdict(of_sum)}
    if wrong := {v for v in by.values() if v not in ("u", "c" if whole.cut else "e")}:
        fail(f"{guard}: the account's own verdict {wrong} is wrong")
    return Seen(by, report.visits, tuple(report.skips))


@dataclass(frozen=True)
class Account:
    long: Seen
    short: Seen
    whole: Plain

    @property
    def landed(self) -> Letter:
        """CA19F's: the longer list for both."""
        return self.long.by["all draws"]

    def printed(self) -> str:
        a, s = self.short.by["all draws"], self.short.by["the sum's"]
        settled = ("c" if self.whole.cut else "e") + "".join(f"({x},{y})" for x, y in self.whole.found)
        return f"{self.landed} {a}{s} {a * 4}{s * 4} {settled} {self.long.nodes},{len(self.long.skips)} {self.short.nodes},{len(self.short.skips)}"


def account(q: Query) -> Account:
    guard = guard_of(q)
    whole = plain(guard, q.fuel)
    long, short = (seen(guard, q.fuel, q.budget, keys, whole) for keys in lists(guard))
    return Account(long, short, whole)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def grid() -> Iterator[Query]:
    for budget in range(7):
        for n in range(5):
            for a in range(3):
                for t in range(7):
                    for fuel in range(5):
                        yield Query("b", (t, n, a), budget, fuel)
        for u in range(3):
            for b in range(4):
                for c in range(3):
                    for t in range(b + 2 * c + 2):
                        for fuel in range(u + b + c + 1):
                            yield Query("w", (t, u, b, c), budget, fuel)


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([program], input="\n".join(requests) + "\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"the program stops: {done.stderr[-1000:]}")
    return done.stdout.splitlines()


COLUMNS: Final = ("query", "budget", "asked", "known by CA19F", "short list, all draws", "short list, the sum's",
                  "lost with all draws: cut", "exhausted", "lost with the sum's: cut", "exhausted", "gained with all draws", "gained with the sum's", "other skips")


def compared(program: Path) -> Iterator[str]:
    queries = list(grid())
    accounts = [account(q) for q in queries]
    for q, x, got in zip(queries, accounts, ask(program, [str(q) for q in queries]), strict=True):
        if got != x.printed():
            fail(f"{q}: the program prints {got!r}; expected {x.printed()!r}")
    if answered := [line for line in ask(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, each with eleven verdicts and five settled outcomes; {len(MALFORMED)} malformed requests refused"
    yield "lost: CA19F knows the status and the shorter list doesn't. gained: the other way round"
    yield " | ".join(COLUMNS)
    rows: dict[tuple[str, int], Counter[str]] = {}
    for q, x in zip(queries, accounts, strict=True):
        row = rows.setdefault((q.name, q.budget), Counter())
        row["asked"] += 1
        row["known"] += x.landed != "u"
        row["other skips"] += x.long.skips != x.short.skips
        for evidence, verdict in x.short.by.items():
            row[evidence] += verdict != "u"
            row[f"lost {x.landed}, {evidence}"] += x.landed != "u" == verdict
            row[f"gained, {evidence}"] += x.landed == "u" != verdict
    a, s = "all draws", "the sum's"
    for (name, budget), row in sorted(rows.items()):
        yield " | ".join(map(str, (name, budget, *(row[c] for c in ("asked", "known", a, s, f"lost c, {a}", f"lost e, {a}", f"lost c, {s}", f"lost e, {s}", f"gained, {a}", f"gained, {s}", "other skips")))))


def example() -> None:
    for budget in (1, 2, 3):
        q = Query("b", (1, 2, 2), budget, 1)
        x = account(q)
        print(f"{q}: {x.printed()}")
        for name, way in (("all draws", x.long), ("the sum's", x.short)):
            print(f"  solver with {name}: {way.by}, {way.nodes} nodes, skipped {[(s.fuel, s.state) for s in way.skips]}")


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca26a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca26a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    match sys.argv[1:]:
        case ["example"]:
            return example()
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
