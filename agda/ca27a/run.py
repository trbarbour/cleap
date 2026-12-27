#!/usr/bin/env python3
"""Step CA27A: the family `late 1 (2k - 2) 2` for larger budgets than Agda computes, compiled, against an account in Python
(doc/reports/REPORT-CA27A.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27a/run.py check'     the comparison, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27a/run.py record'    the same, but write agda/ca27a/recorded.txt
    python3 agda/ca27a/run.py around                                         the account alone: other targets, numbers and fuels

The account of a pruned search is step CA18B's. The query and the two lists of keys are written here once more, with other names for
the keys; only their order matters. The settled outcome comes from a walk of its own, without hints or solver. What the theorem says
of fuel one is a third opinion. No time is measured. Needs `agda` of the study's pin, and works on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca27a" / "recorded.txt"
MALFORMED: Final = ("1 1 2 2", "1 1 2 2 1 1", "x 1 2 2 1", "1 1 2 2 ", "1  1 2 2 1", " 1 1 2 2 1")
Key = tuple[bool, ...]
Letter = Literal["c", "e", "u"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27a: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
pruning: Final = landed("ca18b", "replay.py")            # step CA18B's account of the pruned search


@dataclass(frozen=True)
class Query:
    length: int
    target: int
    value: int
    budget: int
    fuel: int

    def __str__(self) -> str:
        return " ".join(map(str, (self.length, self.target, self.value, self.budget, self.fuel)))

    @property
    def of_the_theorem(self) -> bool:
        return self.target == 1 and self.value == 2 and self.fuel == 1 and self.length >= 1 and self.budget >= 1


Y: Final[Key] = (True,)


def x_keys(length: int) -> tuple[Key, ...]:
    return tuple((False, *(True,) * i) for i in range(length))


def guard_of(q: Query) -> pruning.Guard:
    x: pruning.Number = pruning.Numeral(0)
    for key in reversed(x_keys(q.length)):
        x = pruning.Choice(key, pruning.Numeral(q.value), x)
    y = pruning.Choice(Y, pruning.Numeral(0), pruning.Numeral(q.value))
    Var, Plus = pruning.Var, pruning.Plus
    return pruning.Guard(Plus(Var(1), Plus(Var(1), Var(0))), q.target, (x, y), (x, y))


def settled(q: Query) -> str:
    """`y` is read first and then `x`, all of it even if too much is paid."""
    if q.fuel == 0:
        return "c"
    found = [(x, y) for y in (0, q.value) for x in [q.value] * min(q.length, q.fuel - 1) + [0] * (q.length <= q.fuel - 1) if y + y + x == q.target]
    return ("c" if q.length > q.fuel - 1 else "e") + "".join(f"({x},{y})" for x, y in found)


@dataclass(frozen=True)
class Walk:
    verdict: Letter
    counts: str


def walk(q: Query, keys: tuple[Key, ...]) -> Walk:
    report = pruning.go(guard_of(q), q.fuel, pruning.Solver(keys, q.budget))
    enough = all(sum(k not in dict(s.state) for k in keys) <= s.fuel for s in report.skips)
    return Walk("c" if report.cut else "e" if enough else "u", f"{report.visits},{report.looked},{len(report.skips)}")


@dataclass(frozen=True)
class Account:
    draws: Walk
    short: Walk
    settled: str

    @property
    def lost(self) -> bool:
        return self.draws.verdict != "u" == self.short.verdict

    def printed(self) -> str:
        s = self.short.verdict
        bare = "n" if self.short.verdict != "c" and not self.short.counts.endswith(",0") else s
        return f"{self.draws.verdict} {s}{s}{bare} {self.settled} {self.draws.counts} {self.short.counts}"


def account(q: Query) -> Account:
    xs = x_keys(q.length)
    result = Account(walk(q, (*xs, Y)), walk(q, (Y, *xs)), settled(q))
    for one in (result.draws, result.short):
        if one.verdict not in ("u", result.settled[0]):
            fail(f"{q}: the account's own verdict {one.verdict} is wrong")
    return result


def theorem(q: Query) -> tuple[Letter, Letter]:
    """What `CA27A.Right` says of the two verdicts."""
    gap = q.length + 2 - 2 * q.budget
    return ("u", "u") if gap < 0 else ("c", "u") if gap == 0 else ("c", "c")


# ---------------------------------------------------------------------------------------------------------------------

def grid() -> Iterator[Query]:
    for budget in range(13):
        for length in range(27):
            yield Query(length, 1, 2, budget, 1)
    for budget in range(6):
        for length in range(11):
            for target in range(4):
                for value in range(4):
                    for fuel in range(4):
                        if (target, value, fuel) != (1, 2, 1):
                            yield Query(length, target, value, budget, fuel)


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([program], input="\n".join(requests) + "\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"the program stops: {done.stderr[-1000:]}")
    return done.stdout.splitlines()


def compared(program: Path) -> Iterator[str]:
    queries = list(grid())
    accounts = [account(q) for q in queries]
    for q, x, got in zip(queries, accounts, ask(program, [str(q) for q in queries]), strict=True):
        if got != x.printed():
            fail(f"{q}: the program prints {got!r}; expected {x.printed()!r}")
    if answered := [line for line in ask(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} requests, each with four verdicts, two settled outcomes and the counts of two reports; {len(MALFORMED)} malformed requests refused"
    ours = [(q, x) for q, x in zip(queries, accounts, strict=True) if q.of_the_theorem]
    if wrong := [str(q) for q, x in ours if (x.draws.verdict, x.short.verdict) != theorem(q)]:
        fail(f"the theorem says something else: {wrong}")
    yield f"the theorem's two verdicts are right for all {len(ours)} requests that it speaks of"
    yield ""
    yield "budget | length | CA19F: nodes, constraints, skips | shorter list: the same"
    for q, x in ours:
        if x.lost:
            yield f"{q.budget} | {q.length} | {x.draws.counts} | {x.short.counts}"
    yield ""
    yield "other targets, values and fuels: " + around(zip(queries, accounts, strict=True))


def around(pairs: Iterator[tuple[Query, Account]]) -> str:
    lost = Counter((q.target, q.value, q.fuel) for q, x in pairs if x.lost and not q.of_the_theorem)
    return "; ".join(f"target {t}, value {a}, fuel {m}: {n} lost" for (t, a, m), n in sorted(lost.items())) or "nothing lost"


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca27a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca27a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    match sys.argv[1:]:
        case ["around"]:
            pairs = [(q, account(q)) for q in grid()]
            print(around(iter(pairs)))
            print([str(q) for q, x in pairs if x.lost and not q.of_the_theorem])
            return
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
