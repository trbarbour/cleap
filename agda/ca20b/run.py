#!/usr/bin/env python3
"""Step CA20B: plans run by one walk and branch by branch, compiled, compared with an account that shares no code with the program,
and counted (doc/reports/REPORT-CA20B.md). Run by hand; the study's check covers agda/clients/CA20B and agda/test/refused/CA20B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20b/run.py'          compare and count; a minute and a half
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20b/run.py fault'    two wrong programs, which both have to be noticed

The counts are those of GHC's coverage counters (`-fhpc`) on the generated Haskell: how often each function was entered. They
aren't the counts that the verified `CA20B.Work` keeps, and the two are compared. Nothing is timed. Needs `agda` of the study's
pin on the PATH, and works on a copy.
"""
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
LIMIT: Final = 20.0                       # seconds for one run


def fail(message: str) -> NoReturn:
    sys.exit(f"ca20b: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. A plan is a word of `<` and `>` for the way to a place, so nothing is built. `at` says what is there: the values
# of a block without a draw, None for a block that draws its own place, or "split".

Past = dict[str, bool]


def at(plan: str, d: int, place: str) -> list[int] | None | str:
    match plan:
        case "f":
            return "split" if len(place) < d else None
        case "m":
            return [2] if place.endswith("<") else "split" if len(place) < d else None
        case "l":
            return "split" if place == "" else [7] if place[0] == "<" else "split" if len(place) <= d else None
    fail(f"no plan {plan}")


@dataclass
class Account:
    values: list[int]
    cut: bool = False
    looks: int = 0
    prices: int = 0
    solves: int = 0

    def go(self, plan: str, d: int, place: str, fuel: int, past: Past) -> None:
        here = at(plan, d, place)
        if here == "split":
            self.looks += 1
            if place in past:
                self.go(plan, d, place + "<>"[past[place]], fuel, past)
            elif fuel == 0:
                self.cut = True
            else:
                for side in (False, True):
                    self.go(plan, d, place + "<>"[side], fuel - 1, past | {place: side})
            return
        self.prices += 1
        if here is None and fuel == 0 and place not in past:
            self.cut = True
            return
        self.solves += 1
        self.values += here if isinstance(here, list) else [int(past[place])] if place in past else [0, 1]


def leaves(plan: str, d: int, place: str = "") -> list[str]:
    return leaves(plan, d, place + "<") + leaves(plan, d, place + ">") if at(plan, d, place) == "split" else [place]


def by_branches(plan: str, d: int, past: Past) -> tuple[int, int]:
    """Looks and prices, each branch from the root. Only the first key can have been decided."""
    looks = prices = 0
    for leaf in leaves(plan, d):
        if leaf and "" in past and (leaf[0] == ">") != past[""]:
            looks += 1
        else:
            looks, prices = looks + len(leaf), prices + 1
    return looks, prices


BEFORE: Final[dict[str, Past]] = {"n": {}, "l": {"": False}, "r": {"": True}}


def account(plan: str, before: str, d: int, fuel: int) -> Account:
    found = Account([])
    found.go(plan, d, "", fuel, BEFORE[before])
    return found


def expected(engine: str, plan: str, before: str, d: int, fuel: int) -> str:
    found = account(plan, before, d, fuel)
    if engine == "w":
        return f"{found.looks} {found.prices} {found.solves}\n"
    if engine == "v":
        looks, prices = by_branches(plan, d, BEFORE[before])
        return f"{looks} {prices} {found.solves}\n"
    return f"{'cut' if found.cut else 'exhausted'} {len(found.values)} {sum(found.values)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building, running, counting

COUNTED: Final = {"CA20B.Shared": ("sharedC",), "CA19A.Client": ("solved",), "CA19B.Told": ("solved",), "CA19B.Plan": ("enterC",),
                  "CA18D.Word": ("need",), "CA20B.Plans": ("full", "stem")}


@dataclass(frozen=True)
class Run:
    output: str
    entered: dict[str, int]


class Program:
    def __init__(self, root: Path, change: tuple[str, str] | None = None) -> None:
        for part in ("src", "clients", "ca20b"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        if change:
            source = root / "clients" / "CA20B" / "Program.agda"
            text = source.read_text()
            if text.count(change[0]) != 1:
                fail(f"the place to change isn't there once: {change[0]}")
            source.write_text(text.replace(*change))
        self.at, self.root = root / "ca20b", root
        done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=self.at, capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
        self.places: dict[str, dict[str, int]] = {}
        for module, names in COUNTED.items():
            mix = (self.at / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
            boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
            for name in names:
                # `du_name_12` does the work. `d_name_12` only drops erased arguments, and is counted if there is no other.
                tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name}_\d+"\]', box))}
                if not tops:
                    fail(f"{module}.{name} isn't in the generated code")
                self.places.setdefault(module, {})[name] = tops.get("du", tops.get("d", -1))

    def run(self, request: str) -> Run | None:
        with tempfile.TemporaryDirectory(dir=self.root) as name:
            try:
                done = subprocess.run([str(self.root / "out" / "Main")], input=request + "\n", cwd=name, capture_output=True, text=True, timeout=LIMIT)
            except subprocess.TimeoutExpired:
                return None
            ticks = {m: [int(x) for x in xs.split(",")] for m, xs in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())}
        return Run(done.stdout, {f"{module}.{n}": ticks[module][k] if module in ticks else 0 for module, places in self.places.items() for n, k in places.items()})


# From the meaning of the requests, not from a run
BY_HAND: Final = {"amn 0 0": "cut 0 0\n", "amn 0 1": "exhausted 2 1\n", "bln 0 0": "cut 0 0\n", "eln 0 1": "cut 1 7\n", "aln 0 1": "cut 1 7\n", "sln 0 2": "exhausted 3 8\n",
                  "xfn 1 0": "not a request\n", "afx 1 0": "not a request\n", "axn 1 0": "not a request\n", "afn 1": "not a request\n"}


def check(program: Program) -> None:
    work = dict(BY_HAND)
    for plan in "fml":
        for before in "nlr":
            for d in range(5):
                for fuel in range(8):
                    work |= {f"{e}{plan}{before} {d} {fuel}": expected(e, plan, before, d, fuel) for e in "abeswv"}
    with ThreadPoolExecutor(4) as pool:
        for (request, want), got in zip(work.items(), pool.map(program.run, work), strict=True):
            if got is None or got.output != want:
                fail(f"'{request}' prints {got.output if got else 'nothing'!r}; expected {want!r}")
    print(f"compared: {len(work)} requests, {len(BY_HAND)} of them with results written by hand; none differs")


CASES: Final = [("a full tree", "fn", 8, 9), ("a full tree, fuel for 4 bits", "fn", 8, 4), ("a full tree, no fuel", "fn", 8, 0), ("a stem", "mn", 100, 101), ("a stem, fuel for 10 bits", "mn", 100, 10),
                ("a stem, the first bit decided against the rest", "ml", 100, 101), ("a short side, the other side skipped", "ll", 8, 0)]
LARGE: Final = [("a full tree of 2^60 blocks, no fuel", "fn", 60, 0), ("a full tree of 2^60 blocks, fuel for 4 bits", "fn", 60, 4), ("a short side, 2^60 blocks skipped", "ll", 60, 0)]


def counts(program: Program) -> None:
    print("case | request | engine | looks at a split | prices | calls of the solver | calls that make the plan")
    for name, kind, d, fuel in [*CASES, *LARGE]:
        for engine in "ae" if (name, kind, d, fuel) in CASES else "a":
            request = f"{engine}{kind} {d} {fuel}"
            got = program.run(request)
            if got is None or got.output != expected(engine, kind[0], kind[1], d, fuel):
                fail(f"'{request}' prints {got.output if got else 'nothing'!r}")
            n = got.entered
            looks = n["CA20B.Shared.sharedC"] if engine == "a" else n["CA19B.Plan.enterC"]
            solves = n["CA19A.Client.solved"] if engine == "a" else n["CA19B.Told.solved"]
            seen = f"{looks} {n['CA18D.Word.need']} {solves}\n"
            want = expected("w" if engine == "a" else "v", kind[0], kind[1], d, fuel)
            if seen != want:
                fail(f"'{request}' is counted as {seen!r}, and `Work` says {want!r}")
            print(f"{name} | {request} | {'one walk' if engine == 'a' else 'branches'} | {looks} | {n['CA18D.Word.need']} | {solves} | {n['CA20B.Plans.full'] + n['CA20B.Plans.stem']}", flush=True)
    with ThreadPoolExecutor(3) as pool:
        requests = [f"e{kind} {d} {fuel}" for _, kind, d, fuel in LARGE]
        for request, got in zip(requests, pool.map(program.run, requests), strict=True):
            print(f"{request} | " + (got.output.strip() if got else f"branches: stopped after {LIMIT:.0f} s"))


ONE_WALK: Final = "perform 'a' f δ p = shown (shared rows-A f δ p)"
# The first gives wrong answers. The second gives the right ones, and goes from the root to each block.
FAULTS: Final = {"depth asked for in advance": (ONE_WALK, "perform 'a' f δ p = shown (depth-first-paid f δ p)\n  where open import CA20B.Controls using (depth-first-paid)"),
                 "branch by branch behind the name of one walk": (ONE_WALK, "perform 'a' f δ p = shown (from-store f δ p)")}


def fault(name: str) -> str:
    with tempfile.TemporaryDirectory() as root:
        program = Program(Path(root), FAULTS[name])
        for step in (check, counts):
            try:
                step(program)
            except SystemExit as stop:
                return f"{name}: noticed by `{step.__name__}`: {stop}"
    fail(f"{name}: not noticed")


def main() -> None:
    match sys.argv[1:]:
        case []:
            pass
        case ["fault"]:
            with ThreadPoolExecutor(2) as pool:
                print("\n".join(pool.map(fault, FAULTS)))
            return
        case _:
            fail("nothing, or `fault`")
    with tempfile.TemporaryDirectory() as name:
        program = Program(Path(name))
        check(program)
        counts(program)


if __name__ == "__main__":
    main()
