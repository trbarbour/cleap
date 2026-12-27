#!/usr/bin/env python3
"""Step CA26B: can a known `exhausted` get lost with the shorter key list? A search, a family with a case for each budget, and the
compiled clients against an account in Python (doc/reports/REPORT-CA26B.md). Run by hand; the study's check covers the Agda modules
and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26b/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26b/run.py record'    the same, but write agda/ca26b/recorded.txt
    python3 agda/ca26b/run.py search                                         random guards, and the smallest that lose
    python3 agda/ca26b/run.py family                                         a case for each budget from 1 to 7

The account of a search is step CA18B's. The queries and the lists of keys are written here once more, with other names for the keys;
only their order matters. No time is measured. `check` needs `agda` of the study's pin, and works on a copy.
"""
import random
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
RECORDED: Final = HERE / "ca26b" / "recorded.txt"
MALFORMED: Final = ("n 0 1", "n 0 1 1 1", "s 1 0 5 1 3 2", "f 1 0 5 1 3 2 6 1", "x 0 1 1", "n0 1 1", "n")
SEED: Final = 26
SAMPLES: Final = 60_000
Key = tuple[bool, ...]
Letter = Literal["c", "e", "u"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26b: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
pruning: Final = landed("ca18b", "replay.py")            # step CA18B's account of the pruned search
Choice, Numeral, Plus, Var = pruning.Choice, pruning.Numeral, pruning.Plus, pruning.Var


# ---------------------------------------------------------------------------------------------------------------------
# The keys, and what is known

def once(met: Iterable[Key]) -> tuple[Key, ...]:
    """Each key at the place where it is met last."""
    return tuple(reversed(dict.fromkeys(reversed(tuple(met)))))


def lists(guard: pruning.Guard) -> tuple[tuple[Key, ...], tuple[Key, ...]]:
    """The keys of all draws, and those of the sum, each number at the last place where the sum reads it."""
    places = [i for i in pruning.items(guard.total) if i is not None]
    draws = once(k for number in guard.env for k in pruning.keys(number))
    return draws, once(k for n, i in enumerate(places) if i not in places[n + 1:] for k in pruning.keys(guard.env[i]))


def verdict(report: pruning.Report, counted: tuple[Key, ...]) -> Letter:
    if report.cut:
        return "c"
    return "e" if all(sum(k not in dict(s.state) for k in counted) <= s.fuel for s in report.skips) else "u"


@dataclass(frozen=True)
class Seen:
    known: str                                           # by CA19F, and by CA20F with all draws and with the sum's keys
    settled: str
    walks: tuple[tuple[int, int], tuple[int, int]]       # nodes and skipped subtrees, for CA19F and CA20F
    keys: tuple[int, int]

    @property
    def printed(self) -> str:
        return f"{self.known} {self.settled} " + " ".join(f"{nodes},{skips}" for nodes, skips in self.walks)

    def lost(self) -> Iterator[str]:
        if self.known[0] == "e":
            yield from (evidence for evidence, letter in zip(EVIDENCE, self.known[1:], strict=True) if letter == "u")


EVIDENCE: Final = ("all draws", "the sum's keys")


def seen(guard: pruning.Guard, budget: int, fuel: int) -> Seen:
    draws, of_sum = lists(guard)
    whole = pruning.go(guard, fuel, None)
    long, short = (pruning.go(guard, fuel, pruning.Solver(keys, budget)) for keys in (draws, of_sum))
    if not long.found == short.found == whole.found:
        fail(f"{guard}: the accounts find different answers")
    known = verdict(long, draws) + verdict(short, draws) + verdict(short, of_sum)
    status = "c" if whole.cut else "e"
    if set(known) - {"u", status}:
        fail(f"{guard}: the account's own verdict is wrong")
    return Seen(known, status + "".join(f"({x},{y})" for x, y in whole.found), ((long.visits, len(long.skips)), (short.visits, len(short.skips))), (len(draws), len(of_sum)))


# ---------------------------------------------------------------------------------------------------------------------
# The queries. A parameter has no choice and no key.

@dataclass(frozen=True)
class Query:
    name: str
    arguments: tuple[int, ...]
    budget: int
    fuel: int

    def __str__(self) -> str:
        return " ".join(map(str, (self.name, *self.arguments, self.budget, self.fuel)))


def total(places: list[int]) -> pruning.Sum:
    *some, last = map(Var, places)
    out: pruning.Sum = last
    for place in reversed(some):
        out = Plus(place, out)
    return out


def descend(key: Key, n: int, a: int) -> pruning.Number:
    return Choice(key, Numeral(a), descend((*key, True), n - 1, a)) if n else Numeral(0)


def forked(key: Key, n: int, a: int) -> pruning.Number:
    if n == 0:
        return Numeral(0)
    return Choice(key, Choice((*key, False), Numeral(a), Numeral(a)), descend((*key, True), n - 1, a))


def paid(name: str, t: int, u: int, n: int, a: int, b: int, places: int = 3) -> pruning.Guard:
    """`places` is how often the parameter comes. In Agda it comes three times."""
    first, second, third = (False,), (True, False), (True, True)
    x_key, y_key = (first, second) if name == "f" else (second, first) if name == "g" else (second, third)
    x, y = (descend if name == "s" else forked)(x_key, n, b), Choice(y_key, Numeral(0), Numeral(a))
    drawn = (y, x) if name == "g" else (x, y)
    env = (Numeral(u), *((Choice(first, Numeral(0), Numeral(0)),) if name == "s" else ()), *drawn)
    return pruning.Guard(total([0] * places + [env.index(y), env.index(x)]), t, env, (x, y))


def guard_of(q: Query) -> pruning.Guard:
    if q.name == "n":
        w, c = (False,), (True,)
        x, shown = Choice(c, Choice(c, Numeral(1), Numeral(0)), Numeral(0)), Choice(c, Numeral(0), Numeral(1))
        return pruning.Guard(total([2, 2]), q.arguments[0], (Choice(w, Numeral(0), Numeral(0)), shown, x), (x, shown))
    t, u, n, a, b = q.arguments
    return paid(q.name, t, u, n, a, b)


# ---------------------------------------------------------------------------------------------------------------------
# The search, and a family for all budgets

def weight(a: pruning.Number) -> int:
    return 1 + weight(a.off) + weight(a.on) if isinstance(a, Choice) else 1


def search() -> Iterator[str]:
    """Up to three numbers with up to five keys, which may repeat, in any order and with any that the sum doesn't read."""
    r = random.Random(SEED)
    pool: list[Key] = [(False,) * i + (True,) for i in range(5)]

    def number(depth: int, keys: list[Key]) -> pruning.Number:
        if depth == 0 or r.random() < 0.25:
            return Numeral(r.randrange(3))
        return Choice(r.choice(keys), number(depth - 1, keys), number(depth - 1, keys))
    asked = known = 0
    lost: Counter[tuple[str, int]] = Counter()
    smallest: dict[str, tuple[int, str, int, int]] = {}
    for _ in range(SAMPLES):
        keys = pool[:r.randrange(1, 6)]
        env = tuple(number(r.randrange(1, 4), keys) for _ in range(r.randrange(1, 4)))
        places = [r.randrange(len(env)) for _ in range(r.randrange(1, 4))]
        guard = pruning.Guard(total(places), r.randrange(6), env, (Numeral(0), Numeral(0)))
        for fuel in range(len(lists(guard)[0]) + 1):
            for budget in (1, 2, 3):
                x = seen(guard, budget, fuel)
                asked, known = asked + 1, known + (x.known[0] == "e")
                for evidence in x.lost():
                    lost[evidence, budget] += 1
                    case = (sum(map(weight, env)) + len(places), f"{pruning.sum_text(guard.total, len(env))} = {guard.target}, {', '.join(map(pruning.number_text, env))}", budget, fuel)
                    smallest[evidence] = min(smallest.get(evidence, case), case)
    yield f"search: {SAMPLES} guards, {asked} requests, CA19F knows {known} to be exhausted"
    for evidence in EVIDENCE:
        yield f"  lost with {evidence}: " + ", ".join(f"{lost[evidence, budget]} with a budget of {budget}" for budget in (1, 2, 3))
        if evidence in smallest:
            _, text, budget, fuel = smallest[evidence]
            yield f"    the smallest: budget {budget}, fuel {fuel}, {text}"


def family() -> Iterator[str]:
    """Before `y` is decided there are p hints of n constraints each, p places of the parameter and `y` counted. Then the solver is told
    of `y`, and at `x` that nothing can be paid. The shorter list clashes with the constraint number p * n + 2, and the longer one with the
    next. The longest way has p + n + 2 checks. So the budget k is just too small for the one and not for the other if
    k * (p + n + 2) = p * n + 2. For n = k + 1 that is so with p = k * k + 3 * k - 2."""
    for k in range(1, 8):
        n, p = k + 1, k * k + 3 * k - 2
        if k * (p + n + 2) != p * n + 2:
            fail(f"the formula is wrong for a budget of {k}")
        out = []
        for name, what in (("s", "unused draw"), ("f", "forked number")):
            x = seen(paid(name, 1, 0, n, 1, 3, p - 1), k, n + 1)
            out.append(f"{what} {x.known}, settled {x.settled[0]}, skips {x.walks[0][1]} and {x.walks[1][1]}")
            if x.known != {"s": "eue", "f": "euu"}[name] or x.settled[0] != "e":
                fail(f"nothing is lost for a budget of {k}: {x}")
        yield f"family: budget {k}, {n} choices, {p - 1} places of the parameter, fuel {n + 1}: " + "; ".join(out)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def grid() -> Iterator[Query]:
    for t in range(4):
        for budget in range(6):
            for fuel in range(4):
                yield Query("n", (t,), budget, fuel)
    for name in "sfg":
        for budget in range(5):
            for n in range(8):
                for t in range(4):
                    for u in range(2):
                        for b in (1, 3):
                            for fuel in range(9):
                                yield Query(name, (t, u, n, 1, b), budget, fuel)
        yield Query(name, (1, 0, 16, 1, 3), 3, 17)


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([program], input="\n".join(requests) + "\n", capture_output=True, text=True, timeout=900)
    if done.returncode != 0:
        fail(f"the program stops: {done.stderr[-1000:]}")
    return done.stdout.splitlines()


def compared(program: Path) -> Iterator[str]:
    queries = list(grid())
    accounts = [seen(guard_of(q), q.budget, q.fuel) for q in queries]
    for q, x, got in zip(queries, accounts, ask(program, [str(q) for q in queries]), strict=True):
        if got != x.printed:
            fail(f"{q}: the program prints {got!r}; expected {x.printed!r}")
    if answered := [line for line in ask(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries; {len(MALFORMED)} malformed requests refused"
    yield "query | budget | asked | CA19F knows exhausted | lost with all draws | lost with the sum's keys | with the sum's keys gained"
    rows: dict[tuple[str, int], Counter[str]] = {}
    for q, x in zip(queries, accounts, strict=True):
        row = rows.setdefault((q.name, q.budget), Counter())
        row["asked"] += 1
        row["known"] += x.known[0] == "e"
        row.update(x.lost())
        row["gained"] += x.known[0] == "u" and x.known[2] == "e"
    for (name, budget), row in sorted(rows.items(), key=lambda pair: ("nsfg".index(pair[0][0]), pair[0][1])):
        yield " | ".join(map(str, (name, budget, *(row[c] for c in ("asked", "known", *EVIDENCE, "gained")))))


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca26b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca26b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    match sys.argv[1:]:
        case ["search"]:
            return print(*search(), sep="\n")
        case ["family"]:
            return print(*family(), sep="\n")
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        report = "\n".join((*compared(build(Path(name))), *family(), *search())) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
