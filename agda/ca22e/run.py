#!/usr/bin/env python3
"""Step CA22E: the first answers of a shared plan, compiled, compared with an account that shares no code with the program, and
counted (doc/reports/REPORT-CA22E.md). Run by hand; the study's check covers agda/clients/CA22E and agda/test/refused/CA22E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22e/run.py'          compare and count; three minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22e/run.py counts'   count only
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22e/run.py fault'    three wrong programs, which all have to be noticed

The counts are those of GHC's coverage counters (`-fhpc`) on the generated Haskell: how often each function was entered. They
aren't the counts that the verified `CA22E.Work` keeps, and the two are compared. Nothing is timed. Needs `agda` of the study's
pin on the PATH, and works on a copy.
"""
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
LIMIT: Final = 20.0                       # seconds for one run


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22e: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. A place in a plan is a word of `<` and `>`, so nothing is built. `at` says what is there: "split", or a block as
# the values that its draws give, with the price of the draws. All answers are found, and the page is cut out of them. The work is
# that of a walk which stops when the quota is used up.

Past = dict[str, bool]


@dataclass(frozen=True)
class Block:
    values: tuple[int, ...]
    price: int


def at(plan: str, d: int, place: str, past: Past) -> Block | None:
    """None is a split. A block of `f`, `m`, `l` and `r` that draws has its place as its key, and `past` may have decided it."""
    one = Block((int(past[place]),), 0) if place in past else Block((0, 1), 1)
    nothing = Block((), one.price)
    match plan:
        case "f":
            return None if len(place) < d else one
        case "m":
            return Block((2,), 0) if place.endswith("<") else None if len(place) < d else one
        case "l":
            return None if place == "" else Block((7,), 0) if place[0] == "<" else None if len(place) <= d else one
        case "c":
            return None if place == "" else Block((7,), 0) if place[0] == ">" else None if len(place) <= d else one
        case "n":
            return None if place == "" else Block((7,), 0) if place[0] == "<" else None if len(place) <= d else nothing
        case "r":
            return None if len(place) < d else nothing
        case "w":
            rows = [bits for bits in product((0, 1), repeat=d) if not (d and "" in past) or bits[0] == past[""]]
            return Block(tuple(sum(bit << i for i, bit in enumerate(bits)) for bits in rows), d - int(bool(d) and "" in past))
    fail(f"no plan {plan}")


@dataclass
class Account:
    quota: int
    values: list[int]
    cut: bool = False
    looks: int = 0
    prices: int = 0
    solves: int = 0
    made: int = 0

    def go(self, plan: str, d: int, place: str, fuel: int, past: Past) -> None:
        if len(self.values) >= self.quota:
            return
        here = at(plan, d, place, past)
        if here is None:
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
        if here.price > fuel:
            self.cut = True
            return
        self.solves += 1
        self.made += len(here.values)
        self.values += here.values


BEFORE: Final[dict[str, Past]] = {"n": {}, "l": {"": False}, "r": {"": True}}
WITHOUT_END: Final = 10 ** 9


def account(plan: str, before: str, d: int, fuel: int, quota: int) -> Account:
    found = Account(quota, [])
    found.go(plan, d, "", fuel, BEFORE[before])
    return found


def expected(engine: str, plan: str, before: str, d: int, fuel: int, quota: int) -> str:
    if engine == "w":
        a = account(plan, before, d, fuel, quota)
        return f"{a.looks} {a.prices} {a.solves} {a.made} {min(quota, len(a.values))}\n"
    whole = account(plan, before, d, fuel, WITHOUT_END)
    why = "filled" if len(whole.values) >= quota else "cut" if whole.cut else "exhausted"
    return " ".join([*map(str, whole.values[:quota]), why]) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building, running, counting

COUNTED: Final = {"CA22E.Prefix": ("pagedC",), "CA20B.Shared": ("sharedC",), "CA18D.Word": ("need",), "CA19A.Client": ("solved",), "CA13H.Enumerate": ("extend",),
                  "CA15A.Translate": ("row",)}


@dataclass(frozen=True)
class Run:
    output: str
    entered: dict[str, int]


class Program:
    def __init__(self, root: Path, change: tuple[str, str] | None = None) -> None:
        for part in ("src", "clients", "ca22e"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        if change:
            source = root / "clients" / "CA22E" / "Program.agda"
            text = source.read_text()
            if text.count(change[0]) != 1:
                fail(f"the place to change isn't there once: {change[0]}")
            source.write_text(text.replace(*change))
        self.at, self.root = root / "ca22e", root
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
BY_HAND: Final = {"pfn 9 0 0": "filled\n", "wfn 9 9 0": "0 0 0 0 0\n", "pln 0 1 1": "7 filled\n", "pln 0 1 2": "7 cut\n", "pln 0 2 2": "7 0 filled\n", "pln 0 2 4": "7 0 1 exhausted\n",
                  "bnn 1 9 2": "7 exhausted\n", "tnn 1 9 1": "7 filled\n", "wnn 1 9 2": "2 3 3 1 1\n", "pwn 2 2 3": "0 2 1 filled\n", "pwn 2 1 3": "cut\n", "pcn 1 1 1": "7 filled\n", "pcn 1 1 2": "7 cut\n", "own 2 2 9": "0 2 1 3 exhausted\n",
                  "xfn 1 0 1": "not a request\n", "pfx 1 0 1": "not a request\n", "pxn 1 0 1": "not a request\n", "pfn 1 1": "not a request\n"}


def check(program: Program) -> None:
    work = dict(BY_HAND)
    for plan in "fmlcwnr":
        for before in "nlr":
            for d in range(4):
                for fuel in (0, 1, 2, 3, 5):
                    for quota in (0, 1, 2, 3, 5, 99):
                        work |= {f"{e}{plan}{before} {d} {fuel} {quota}": expected(e, plan, before, d, fuel, quota) for e in "pbostw"}
    with ThreadPoolExecutor(4) as pool:
        for (request, want), got in zip(work.items(), pool.map(program.run, work), strict=True):
            if got is None or got.output != want:
                fail(f"'{request}' prints {got.output if got else 'nothing'!r}; expected {want!r}")
    print(f"compared: {len(work)} requests, {len(BY_HAND)} of them with results written by hand; none differs")


CASES: Final = [("a full tree of 256 blocks", "fn", 8, 9, k) for k in (0, 1, 9, 511, 512, 513)] + [
    ("one answer, 256 failing blocks", "nn", 8, 10, 1), ("one answer, 256 failing blocks", "nn", 8, 10, 2),
    ("one answer, then too little fuel", "ln", 8, 4, 1), ("one answer, then too little fuel", "ln", 8, 4, 2),
    ("one block with 1,024 rows", "wn", 10, 10, 1), ("one block with 1,024 rows", "wn", 10, 10, 9), ("one block with 1,024 rows", "wn", 10, 10, 1025)]
LARGE: Final = [("one answer, 2^60 blocks beside it", "ln", 60, 99, 1), ("a full tree of 2^60 blocks", "fn", 60, 99, 9), ("one block with 2^60 rows", "wn", 60, 60, 3)]


def counts(program: Program) -> None:
    print("case | quota | engine | looks | prices | solver calls | steps in the solver's list | steps that turn rows into bits | `Work`: rows made")
    for name, kind, d, fuel, quota in [*CASES, *LARGE]:
        for engine in "po" if (name, kind, d, fuel, quota) in CASES else "p":
            request = f"{engine}{kind} {d} {fuel} {quota}"
            got = program.run(request)
            if got is None or (engine == "p" and kind != "wn" or d < 60) and got.output != wanted(engine, kind, d, fuel, quota):
                fail(f"'{request}' prints {got.output if got else 'nothing'!r}")
            n = got.entered
            looks = n["CA22E.Prefix.pagedC" if engine == "p" else "CA20B.Shared.sharedC"]
            a = account(kind[0], kind[1], d, fuel, quota if engine == "p" else WITHOUT_END) if d < 60 or kind != "wn" else None
            # GHC solves a block only when a row or the end of its rows is asked for. The whole search looks at every price before
            # its page is cut out, but need not solve every block. A page solves the blocks it goes through.
            seen, said = (looks, n["CA18D.Word.need"], n["CA19A.Client.solved"]), (a.looks, a.prices, a.solves) if a else (0, 0, 0)
            if a and (seen != said if engine == "p" else seen[:2] != said[:2] or seen[2] > said[2]):
                fail(f"'{request}' is counted as {n}, and the account says {a.looks} {a.prices} {a.solves}")
            print(f"{name} | {quota} | {'page' if engine == 'p' else 'whole, then its page'} | {looks} | {n['CA18D.Word.need']} | {n['CA19A.Client.solved']} | "
                  f"{n['CA13H.Enumerate.extend']} | {n['CA15A.Translate.row']} | {a.made if a else '2^60'}", flush=True)
    with ThreadPoolExecutor(3) as pool:
        requests = [f"o{kind} {d} {fuel} {quota}" for _, kind, d, fuel, quota in LARGE]
        for request, got in zip(requests, pool.map(program.run, requests), strict=True):
            print(f"{request} | " + (got.output.strip() if got else f"whole, then its page: stopped after {LIMIT:.0f} s"))


def wanted(engine: str, kind: str, d: int, fuel: int, quota: int) -> str:
    if d < 60:
        return expected(engine, kind[0], kind[1], d, fuel, quota)
    a = account(kind[0], kind[1], d, fuel, quota)        # the whole can't be listed
    return " ".join([*map(str, a.values[:quota]), "filled"]) + "\n"


ONE_PAGE: Final = "perform 'p' f k δ p = shown (paged rows-A k f δ p)"
NAMES: Final = "\n  where open import CA22E.Controls using (module Wrong ; rest-only ; whole-again ; as-it-is ; forgotten)"
# The first two give wrong pages. The third gives the right ones, and runs the whole plan.
FAULTS: Final = {"the right side gets the whole quota": (ONE_PAGE, "perform 'p' f k δ p = shown (Wrong.go whole-again as-it-is filled k f δ p)" + NAMES),
                 "a cut on the left is dropped": (ONE_PAGE, "perform 'p' f k δ p = shown (Wrong.go rest-only forgotten filled k f δ p)" + NAMES),
                 "the whole result behind the name of a page": (ONE_PAGE, "perform 'p' f k δ p = shown (page-of k (shared rows-A f δ p))")}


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
        case [] | ["counts"]:
            pass
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(fault, FAULTS)))
            return
        case _:
            fail("nothing, `counts` or `fault`")
    with tempfile.TemporaryDirectory() as name:
        program = Program(Path(name))
        if sys.argv[1:] != ["counts"]:
            check(program)
        counts(program)


if __name__ == "__main__":
    main()
