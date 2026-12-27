#!/usr/bin/env python3
"""Step CA27B: how much fuel a search needs to end, against what the evidence counts, compiled and in an account in Python
(doc/reports/REPORT-CA27B.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27b/run.py check'     the comparison, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27b/run.py record'    the same, but write agda/ca27b/recorded.txt

The account of a pruned search is step CA18B's. The queries, the lists of keys and the reference are written here once more. The
reference walks every way without hints or solver, and notes the largest number of different keys on one of them. No time is
measured. Needs `agda` of the study's pin, and works on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca27b" / "recorded.txt"
MALFORMED: Final = ("c 1 1 1 1", "c 1 1 1 1 1 1", "w 1 1 1 1 1", "x 1 1 1 1 1", "b 1 1 x 1 1", "s1 1 1 1 1", "c")
NAMES: Final = {"c": "change, both draws in the sum", "w": "wider, an unused draw", "b": "bundle, a dependent draw", "s": "shown, a draw behind the test"}
Key = tuple[bool, ...]
Letter = Literal["c", "e", "u"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27b: {message}")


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
# The queries, without their parameters, which have no choices

@dataclass(frozen=True)
class Query:
    name: str
    arguments: tuple[int, ...]

    def text(self, budget: int, fuel: int) -> str:
        return " ".join(map(str, (self.name, *self.arguments, budget, fuel)))


def up_to(key: Key, bound: pruning.Number) -> pruning.Number:
    """`upTo` of a number that may have choices of its own: they stay in front."""
    match bound:
        case pruning.Numeral(n):
            return pruning.up_to(key, n)
        case pruning.Choice(k, off, on):
            return pruning.Choice(k, up_to(key, off), up_to(key, on))
    fail(f"no bound {bound}")


def plus(a: pruning.Number, b: pruning.Number) -> pruning.Number:
    match a, b:
        case pruning.Numeral(m), pruning.Numeral(n):
            return pruning.Numeral(m + n)
        case pruning.Numeral(), pruning.Choice(k, off, on):
            return pruning.Choice(k, plus(a, off), plus(a, on))
        case pruning.Choice(k, off, on), _:
            return pruning.Choice(k, plus(off, b), plus(on, b))
    fail(f"no sum {a} {b}")


def mostly(key: Key, n: int, a: int) -> pruning.Number:
    return pruning.Choice(key, pruning.Numeral(a), mostly((False, True, *key), n - 1, a)) if n else pruning.Numeral(0)


def guard_of(q: Query) -> pruning.Guard:
    first, second, third = (False, False), (False, False, True), (False, False, True, True)
    Var, Plus, Numeral, Choice = pruning.Var, pruning.Plus, pruning.Numeral, pruning.Choice
    twice = Plus(Var(1), Var(1))
    match q.name, q.arguments:
        case "c", (t, b, c):
            x, y = up_to(first, Numeral(b)), up_to(second, Numeral(c))
            return pruning.Guard(Plus(Var(0), twice), t, (x, y), (x, y))
        case "w", (t, u, b, c):
            x, w, y = up_to(first, Numeral(b)), up_to(second, Numeral(u)), up_to(third, Numeral(c))
            return pruning.Guard(Plus(Var(0), Plus(Var(2), Var(2))), t, (x, w, y), (x, y))
        case "b", (b, t, c):
            x = up_to(first, Numeral(b))
            y, z = up_to(second, x), up_to(third, Numeral(c))
            return pruning.Guard(Plus(Plus(Var(0), pruning.Up(twice)), Plus(Var(2), Plus(Var(2), Var(2)))), t, (x, y, z), (plus(x, y), z))
        case "s", (t, n, a):
            w, y, x = Choice(first, Numeral(0), Numeral(0)), Choice(second, Numeral(0), Numeral(a)), mostly(third, n, a)
            return pruning.Guard(Plus(Var(1), Plus(Var(1), Var(2))), t, (w, y, x), (x, w))
    fail(f"no query {q}")


def listed_once(met: list[Key]) -> tuple[Key, ...]:
    """Each key at the place where it is met last."""
    return tuple(k for i, k in enumerate(met) if k not in met[i + 1:])


def lists(guard: pruning.Guard) -> tuple[tuple[Key, ...], tuple[Key, ...]]:
    """The keys of all draws, and those of the sum."""
    places = [i for i in pruning.items(guard.total) if i is not None]
    last = [i for n, i in enumerate(places) if i not in places[n + 1:]]
    return (listed_once([k for number in guard.env for k in pruning.keys(number)]), listed_once([k for i in last for k in pruning.keys(guard.env[i])]))


# ---------------------------------------------------------------------------------------------------------------------
# The reference

@dataclass(frozen=True)
class Way:
    asked: int                                           # different keys on the way
    pays: tuple[int, int] | None


def ways(guard: pruning.Guard) -> Iterator[Way]:
    """Every way to its end, however much fuel it takes, in the order of the search."""
    places = pruning.items(guard.total)
    order = [i for i in places if i is not None]
    units = len(places) - len(order)

    def read(numbers: tuple[pruning.Number, ...], values: tuple[int, ...], decided: dict[Key, bool]) -> Iterator[Way]:
        if len(values) == len(order) and sum(values) + units != guard.target:
            yield Way(len(decided), None)
        elif len(values) == len(numbers):
            yield Way(len(decided), (values[-2], values[-1]))
        else:
            a = numbers[len(values)]
            while isinstance(a, pruning.Choice) and a.key in decided:
                a = a.on if decided[a.key] else a.off
            if isinstance(a, pruning.Choice):
                for bit in (False, True):
                    yield from read(numbers, values, {**decided, a.key: bit})
            else:
                yield from read(numbers, (*values, a.value), decided)
    yield from read((*(guard.env[i] for i in order), *guard.pair), (), {})


@dataclass(frozen=True)
class Seen:
    """What doesn't depend on budget and fuel."""
    guard: pruning.Guard
    draws: tuple[Key, ...]
    of_sum: tuple[Key, ...]
    ways: tuple[Way, ...]

    @property
    def longest(self) -> int:
        return max(w.asked for w in self.ways)

    def settled(self, fuel: int) -> str:
        return ("e" if self.longest <= fuel else "c") + "".join(f"({w.pays[0]},{w.pays[1]})" for w in self.ways if w.pays and w.asked <= fuel)


@cache
def seen(q: Query) -> Seen:
    guard = guard_of(q)
    return Seen(guard, *lists(guard), tuple(ways(guard)))


@dataclass(frozen=True)
class Account:
    landed: Letter                                       # CA19F
    by_draws: Letter                                     # the shorter list, with either evidence
    by_sum: Letter
    printed: str


def account(q: Query, budget: int, fuel: int) -> Account:
    s = seen(q)

    def verdict(report: pruning.Report, counted: tuple[Key, ...]) -> Letter:
        if report.cut:
            return "c"
        return "e" if all(sum(k not in dict(skip.state) for k in counted) <= skip.fuel for skip in report.skips) else "u"
    long, short = (pruning.go(s.guard, fuel, pruning.Solver(keys, budget)) for keys in (s.draws, s.of_sum))
    three = verdict(long, s.draws), verdict(short, s.draws), verdict(short, s.of_sum)
    settled = s.settled(fuel)
    if any(v not in ("u", settled[0]) for v in three):
        fail(f"{q}: the account's own verdicts {three} are wrong")
    bare = "c" if short.cut else "n" if short.skips else "e"
    return Account(*three, f"{three[0]} {three[1]}{three[2]}{bare} {len(s.draws)},{len(s.of_sum)} {settled}")


# ---------------------------------------------------------------------------------------------------------------------

def queries() -> Iterator[Query]:
    for b in range(5):
        for c in range(4):
            for t in range(b + 2 * c + 2):
                yield Query("c", (t, b, c))
                for u in range(3):
                    if b < 4 and c < 3:
                        yield Query("w", (t, u, b, c))
    for b in range(4):
        for c in range(2):
            for t in range(9):
                yield Query("b", (b, t, c))
    for t in range(5):
        for n in range(4):
            for a in range(3):
                yield Query("s", (t, n, a))


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([program], input="\n".join(requests) + "\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"the program stops: {done.stderr[-1000:]}")
    return done.stdout.splitlines()


def compared(program: Path) -> Iterator[str]:
    asked = [(q, budget, fuel) for q in queries() for budget in (0, 1, 2, 3, 20) for fuel in range(len(seen(q).draws) + 2)]
    accounts = [account(*one) for one in asked]
    for (q, budget, fuel), x, got in zip(asked, accounts, ask(program, [q.text(budget, fuel) for q, budget, fuel in asked]), strict=True):
        if got != x.printed:
            fail(f"{q.text(budget, fuel)}: the program prints {got!r}; expected {x.printed!r}")
    if answered := [line for line in ask(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} requests, each with four verdicts, two prices and the settled outcome; {len(MALFORMED)} malformed requests refused"
    yield ""
    yield "query | arguments | the longest way has all draws' keys | the sum's keys"
    for name, words in NAMES.items():
        ours = [seen(q) for q in queries() if q.name == name]
        yield f"{words} | {len(ours)} | {sum(s.longest == len(s.draws) for s in ours)} | {sum(s.longest >= len(s.of_sum) for s in ours)}"
    yield ""
    yield "query | requests | the search ends | then unknown to CA19F | to the short list with all draws | with the sum's"
    for name, words in NAMES.items():
        row: Counter[str] = Counter()
        for (q, _, fuel), x in zip(asked, accounts, strict=True):
            if q.name == name:
                ends = seen(q).longest <= fuel
                row["all"] += 1
                row["ends"] += ends
                for who, v in (("landed", x.landed), ("draws", x.by_draws), ("sum", x.by_sum)):
                    row[who] += ends and v == "u"
        yield f"{words} | " + " | ".join(str(row[c]) for c in ("all", "ends", "landed", "draws", "sum"))


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca27b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca27b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    if sys.argv[1:] not in (["check"], ["record"]):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        report = "\n".join(compared(build(Path(name)))) + "\n"
    print(report, end="")
    if sys.argv[1] == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
