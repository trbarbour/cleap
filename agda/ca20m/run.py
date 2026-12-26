#!/usr/bin/env python3
"""Step CA20M: the payment with a fee and its direct status, compiled, compared and counted (doc/reports/REPORT-CA20M.md). Run
by hand; the study's check covers agda/clients/CA20M and agda/test/refused/CA20M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20m/run.py check'     results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20m/run.py record'    the same, but write agda/ca20m/recorded.txt

Needs `agda` of the study's pin on the PATH, and works on a copy. The expected results come from the account below, which draws
number by number and knows neither the generated programs nor the rule. Calls are counted by GHC (`-fhpc`) in a program of its
own, built with -O0; no source is changed for it. No time is measured.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca20m" / "recorded.txt"
PLENTY: Final = 10 ** 6                                  # more than any query here asks of the solver
FEE, PARTIAL = "f", "o"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca20m: {message}")


@dataclass(frozen=True)
class Case:
    guard: str
    t: int
    b: int
    c: int
    fuel: int

    def text(self, engine: str, demand: str, budget: int = PLENTY) -> str:
        return f"{engine}{self.guard}{demand} {self.t} {self.b} {self.c} {budget} {self.fuel}"

    def expected(self, demand: str) -> str:
        found, complete, _ = searched(self)
        status = "exhausted" if complete else "cut"
        return ("".join(f"{x},{y} " for x, y in found) if demand == "l" else "") + status


def draws(bound: int, fuel: int) -> Iterator[tuple[int | None, int, int]]:
    """The numbers from the bound down to 0, each with the fuel that is left and the choices opened since the last one. One unit
    is paid for each choice between a number and all lower ones. `None` is a cut."""
    for number in range(bound, 0, -1):
        if fuel == 0:
            yield None, 0, 1
            return
        fuel -= 1
        yield number, fuel, 1
    yield 0, fuel, 0


@cache
def searched(q: Case) -> tuple[list[tuple[int, int]], bool, int]:
    """The payments in the order of the search, whether it is complete, and how many choices it opened."""
    found: list[tuple[int, int]] = []
    complete, opened = True, 0
    outer, inner = (q.c, q.b) if q.guard == FEE else (q.b, q.c)      # the fee's guard asks for the twos first
    for first, left, new in draws(outer, q.fuel):
        opened += new
        if first is None:
            complete = False
            continue
        if q.guard == PARTIAL and first + 1 != q.t:                  # rejected before the twos are drawn
            continue
        for second, _, more in draws(inner, left):
            opened += more
            if second is None:
                complete = False
            elif q.guard == PARTIAL:
                found.append((first, second))
            elif 2 * first + 1 + second == q.t:
                found.append((second, first))
    return found, complete, opened


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ()}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca20m"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca20m", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")

    def printed(self, name: str, requests: list[str], counts: Path) -> list[str]:
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.root / name / "Main")], input="".join(r + "\n" for r in requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "LANG": "C.UTF-8", "HPCTIXFILE": str(counts)}, cwd=self.root)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        return done.stdout.splitlines()

    def entered(self, counts: str, module: str, function: str) -> int:
        """How often the function of that name in the generated module was entered, read as in step CA19H."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca20m" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


def grid() -> Iterator[Case]:
    for guard, most in ((FEE, lambda b, c: b + 2 * c + 1), (PARTIAL, lambda b, c: b + 1)):
        for b in range(5):
            for c in range(4):
                for t in range(most(b, c) + 2):
                    for fuel in range(b + c + 2):
                        yield Case(guard, t, b, c, fuel)


LARGE: Final = [Case(FEE, t, 120, 60, fuel) for t in (0, 1, 121, 241, 242) for fuel in (0, 90, 179, 180)]
MALFORMED: Final = ("pf 1 1 1 1 1", "pfx 1 1 1 1 1", "pzl 1 1 1 1 1", "zfl 1 1 1 1 1", "pfl 1 1 1 1", "pf", "")


def compared(programs: Programs) -> list[str]:
    small = list(grid())
    work = [(x.text(e, d, k), x.expected(d)) for x in small for e in "psr" for d in "le" for k in ((PLENTY,) if e == "r" else (0, 1, PLENTY))]
    work += [(x.text(e, "l"), x.expected("l")) for x in LARGE for e in "pr"]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{request}' prints {line[:200]!r}; expected {want[:200]!r}")
    fees, partials = ([x for x in small if x.guard == guard] for guard in (FEE, PARTIAL))
    lines = [f"compared: {len(fees)} small payments with the fee, {len(partials)} with the partial guard and {len(LARGE)} large ones, {len(work)} requests"]
    # Rules for the status that are wrong. The grid has to notice each of them.
    for name, cases, rule in (("with the fee, one unit too few", fees, lambda x: x.b + x.c - 1), ("with the fee, one unit too many", fees, lambda x: x.b + x.c + 1),
                              ("with the fee, a unit for the fee below it", fees, lambda x: x.b + x.c + (x.t == 0)), ("with the partial guard, both bounds", partials, lambda x: x.b + x.c),
                              ("with the partial guard, the first bound", partials, lambda x: x.b)):
        wrong = sum((rule(x) <= x.fuel) != searched(x)[1] for x in cases)
        if not wrong:
            fail(f"the grid doesn't notice the rule: {name}")
        lines.append(f"  a wrong rule, {name}: noticed at {wrong} of {len(cases)}")
    if any((x.b + x.c <= x.fuel) != searched(x)[1] for x in [*fees, *LARGE]):
        fail("the account doesn't have the rule")
    return lines


COUNTED: Final = [Case(FEE, 0, 4, 2, 5), Case(FEE, 4, 4, 2, 5), Case(FEE, 4, 4, 2, 6), Case(FEE, 10, 4, 2, 5)] + [
    Case(FEE, t, 120, 60, fuel) for t in (0, 121, 241, 242) for fuel in (90, 179, 180)] + [Case(PARTIAL, 9, 4, 2, 4), Case(PARTIAL, 4, 4, 2, 5), Case(PARTIAL, 4, 4, 2, 6)]
FUNCTIONS: Final = {"opened": ("Kics.Runtime", "du_search"), "walk": ("CA19G.Tools", "du_walk"), "settled": ("CA19G.Tools", "du_settled'45'by")}


def counted(programs: Programs) -> list[str]:
    """Each request is a process of its own."""
    def one(request: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{request.replace(' ', '-')}.tix"
        printed = programs.printed("counting", [request], tix)
        text = tix.read_text()
        return "\n".join(printed), {what: programs.entered(text, *where) for what, where in FUNCTIONS.items()}

    requests = {(x, e, d): x.text(e, d) for x in COUNTED for e in "psr" for d in "le"}
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(requests, pool.map(one, requests.values()), strict=True))
    lines = ["calls: nodes of the reference | nodes of the walk | skipped subtrees settled", "guard t b c fuel | reference | settled | client | client, the status alone"]
    for x in COUNTED:
        for e in "psr":
            for d in "le":
                if seen[x, e, d][0] != x.expected(d):
                    fail(f"{x.text(e, d)} prints {seen[x, e, d][0]!r}")
        cells = {key: tuple(seen[x, *key][1].values()) for key in (("r", "l"), ("s", "l"), ("p", "l"), ("p", "e"))}
        walk = cells["s", "l"][1]
        # The generic status walks for a guard without the rule, and only then.
        want = {("p", "l"): (0, walk, 0), ("p", "e"): (0, 0, 0)} if x.guard == FEE else {("p", "l"): cells["s", "l"], ("p", "e"): cells["s", "l"]}
        for key, value in want.items():
            if cells[key] != value:
                fail(f"{x}, {key}: calls {cells[key]}; expected {value}")
        if cells["r", "l"][0] < searched(x)[2] or cells["r", "l"][1:] != (0, 0):
            fail(f"{x}: the reference has {cells['r', 'l']}, but opens {searched(x)[2]} choices")
        lines.append(f"{'fee' if x.guard == FEE else 'partial'} {x.t} {x.b} {x.c} {x.fuel} | " + " | ".join(", ".join(map(str, cell)) for cell in cells.values()))
    return lines


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    if shutil.which("agda") is None:
        fail("needs `agda` of the study's pin on the PATH")
    with tempfile.TemporaryDirectory() as name:
        programs = Programs(Path(name))
        with ThreadPoolExecutor(2) as pool:
            list(pool.map(programs.build, ("usual", "counting")))
        report = "\n".join([*compared(programs), *counted(programs)]) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
