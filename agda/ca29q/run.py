#!/usr/bin/env python3
"""Step CA29Q: CA28O's typed chain, the two installed clients and the proposed one, against an account in Python. Compiled, compared,
counted and measured (doc/reports/REPORT-CA29Q.md). Run by hand; the study's check covers agda/clients/CA29Q and
agda/test/refused/CA29Q only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29q/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29q/run.py record'                the same, but write agda/ca29q/recorded/check.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29q/run.py fault'                 wrong programs; the comparison must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29q/run.py erased'                certificates that crash when they are looked at
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29q/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29q/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca29q/run.py table <raw.csv>                                            the summary, from the raw samples

The account of a pruned search is step CA18B's, and that of the queries is step CA28O's. The ordinary search is found in two ways: by
CA18B's account, and by running the query again for each choice, which also covers the queries without hints. How often a function was
entered is GHC's own count (`-fhpc`), and the times are of a build without it. Needs `agda` of the study's pin, works on a copy; run
nothing else while it measures.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29q" / "recorded" / "check.txt"
MALFORMED: Final = ("c", "cp", "cp- 1 0 1 1 1", "cp- 1 0 1 1 1 1 1", "zp- 1 0 1 1 1 1", "cx- 1 0 1 1 1 1", "cp-3 1 0 1 1 1 1", "cp-000 1 0 1 1 1 1", "cpq 1 0 1 1 1 1", "bc- 1 0 1 1 1 1", "cp- 1 0 x 1 1 1")
Key = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29q: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
chains: Final = landed("ca28o")                          # queries after decisions, and what certifies a path
wide: Final = chains.wide                                # GHC's counters and the clock
pruning: Final = chains.pruning                          # step CA18B's account of the pruned search


# ---------------------------------------------------------------------------------------------------------------------
# The account

WAYS: Final = {"c": "certified chain", "P": "proposal, quick", "p": "proposal, settled", "I": "Improved, quick", "i": "Improved, settled", "L": "Client, quick", "l": "Client, settled", "o": "ordinary"}
QUICK: Final = "PIL"
OPEN: Final[Key] = (True, True, True)                    # the key of a drawn target


@dataclass(frozen=True)
class Query:
    name: str
    t: int
    u: int
    b: int
    c: int
    preset: str = ""                                     # a digit for each key: open, first side, second side
    how: str = "-"                                       # at once, or a session

    def text(self, way: str, budget: int, fuel: int) -> str:
        return f"{self.name}{way}{self.how}{self.preset} {self.t} {self.u} {self.b} {self.c} {budget} {fuel}"

    @property
    def hinted(self) -> bool:
        return self.name in "cwb"

    def theirs(self) -> chains.Query:
        return chains.Query(self.name, self.t, self.u, self.b, self.c, self.preset)


Read = Callable[[pruning.Number], int]


def numbers(q: Query) -> tuple[pruning.Number, ...]:
    """The draws, as step CA18B's account has them. A product and a drawn target are the only ones of this step."""
    env = chains.bare_guard(chains.Query("c" if q.name in "ax" else q.name, q.t, q.u, q.b, q.c)).env
    return env[4:] if q.name == "w" else env             # there the four arguments come first


def body(q: Query, env: tuple[pruning.Number, ...], read: Read) -> tuple[int, int] | None:
    """The query's text. `minus` reads the whole sum before the target, and then the pair is read."""
    match q.name:
        case "c" | "x":
            owed = read(env[0]) + (read(env[1]) + read(env[1]))
            target = q.t if q.name == "c" else read(chains.dependent.up_to(OPEN, pruning.Numeral(q.t)))
        case "w":
            owed, target = read(env[0]) + 2 * read(env[2]), q.t
        case "b":
            owed, target = read(env[0]) + 2 * read(env[1]) + 1 + 3 * read(env[2]), q.t
        case "a":
            owed, target = sum(read(env[1]) for _ in range(read(env[0]))), q.t
        case _:
            fail(f"no query {q}")
    if owed != target:
        return None
    return (read(env[0]) + read(env[1]), read(env[2])) if q.name == "b" else (read(env[0]), read(env[-1]))


class Undecided(Exception):
    def __init__(self, key: Key) -> None:
        self.key = key


def again(q: Query, fuel: int, decided: dict[Key, bool]) -> tuple[bool, list[tuple[int, int]]]:
    """The ordinary search: the query is run again for each choice. Whether it is cut, and the answers."""
    env = numbers(q)

    def read(state: dict[Key, bool], a: pruning.Number) -> int:
        match a:
            case pruning.Numeral(value):
                return value
            case pruning.More(by, of):
                return by + read(state, of)
            case pruning.Choice(key, off, on):
                if key not in state:
                    raise Undecided(key)
                return read(state, on if state[key] else off)
        fail(f"no number {a}")

    def go(state: dict[Key, bool], fuel: int) -> tuple[bool, list[tuple[int, int]]]:
        try:
            found = body(q, env, lambda a: read(state, a))
            return False, [found] if found else []
        except Undecided as at:
            if fuel == 0:
                return True, []
            (cut, xs), (also, ys) = (go({**state, at.key: b}, fuel - 1) for b in (False, True))
            return cut or also, xs + ys
    return go(decided, fuel)


def met(q: Query) -> list[Key]:
    """The keys of the query's whole tree from the top, with both sides of a choice that comes again."""
    env = numbers(q)

    def go(taken: tuple[bool, ...]) -> list[Key]:
        left = list(taken)                               # what each choice does, in the order of reading

        def read(a: pruning.Number) -> int:
            value = 0
            while True:
                match a:
                    case pruning.Numeral(by):
                        return value + by
                    case pruning.More(by, of):
                        value, a = value + by, of
                    case pruning.Choice(key, off, on):
                        if not left:
                            raise Undecided(key)
                        a = on if left.pop(0) else off
                    case _:
                        fail(f"no number {a}")
        try:
            body(q, env, read)
            return []
        except Undecided as at:
            return [at.key, *go((*taken, False)), *go((*taken, True))]
    return go(())


@cache
def keys_of(q: Query) -> tuple[Key, ...]:
    """The keys in the order of the digits: those of the draws, or else those of the tree."""
    if q.hinted:
        return tuple(chains.dependent.lists(chains.bare_guard(q.theirs()))[0])
    return tuple(chains.dependent.listed_once(met(q)))


def decisions(q: Query) -> dict[Key, bool]:
    return {k: digit == "2" for k, digit in zip(keys_of(replace(q, preset="", how="-")), q.preset) if digit != "0"} if q.preset else {}


@dataclass(frozen=True)
class Account:
    status: str
    found: tuple[tuple[int, int], ...]


@cache
def reference(q: Query, fuel: int) -> Account:
    if not q.hinted or len(q.preset) + fuel < 6 or fuel < 3:
        cut, found = again(q, fuel, decisions(q))
        truth = Account("c" if cut else "e", tuple(found))
        if not q.hinted:
            return truth
    s = chains.seen(q.theirs())
    report = pruning.go(s.bare, fuel, None, s.decided)
    other = Account("c" if report.cut else "e", tuple(report.found))
    if len(q.preset) + fuel < 6 or fuel < 3:
        if other != truth:
            fail(f"{q}, {fuel}: the two accounts of the ordinary search differ")
    return other


@dataclass(frozen=True)
class Pruned:
    status: str
    visits: int
    looked: int


@cache
def pruned(q: Query, budget: int, fuel: int, improved: bool) -> Pruned:
    """CA19F.Client gives the solver the keys of all draws, and judges by them. CA19F.Improved gives it the first one of them
    and the sum's, and judges by the sum's."""
    s, truth = chains.seen(q.theirs()), reference(q, fuel)
    judged = s.of_sum if improved else s.draws
    given = (*s.draws[:1], *(k for k in s.of_sum if k != s.draws[0])) if improved and s.draws else judged
    report = pruning.go(s.guard, fuel, pruning.Solver(given, budget))
    known = "c" if report.cut else "e" if all(sum(k not in dict(skip.state) for k in judged) <= skip.fuel for skip in report.skips) else "u"
    if tuple(report.found) != truth.found or known not in ("u", truth.status):
        fail(f"{q}, {budget}, {fuel}: the account disagrees with itself")
    return Pruned(known, report.visits, report.looked)


def way_of(q: Query) -> str:
    return "h" if not q.hinted else "g" if chains.seen(q.theirs()).certifies(None) else "r"


def status(q: Query, way: str, budget: int, fuel: int) -> str:
    truth = reference(q, fuel).status
    if way not in QUICK or not q.hinted:
        return truth
    said = pruned(q, budget, fuel, way != "L").status
    if said == "u" and way == "P" and way_of(q) == "g":
        if truth != "c":
            fail(f"{q}, {fuel}: the path is good, and the search ends")
        return "c"
    return said


def printed(q: Query, way: str, budget: int, fuel: int) -> str:
    if way == "w":
        return way_of(q)
    if q.how == "-":
        return status(q, way, budget, fuel) + "".join(f" ({x},{y})" for x, y in reference(q, fuel).found)
    replies = ""
    for n, digit in enumerate(q.preset, 1):              # a session: a reply after each decision
        if digit != "0":
            now = replace(q, preset=q.preset[:n], how="-")
            found = reference(now, fuel).found
            replies += f"{status(now, way, budget, fuel)}{len(found)}:{sum(map(sum, found))} "
    return replies


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def queries() -> Iterator[Query]:
    for b, c in product(range(5), range(4)):
        yield from (Query("c", t, 0, b, c) for t in range(b + 2 * c + 2))
    for u, b, c in product(range(1, 3), range(4), range(3)):
        yield from (Query("w", t, u, b, c) for t in range(b + 2 * c + 2))
    yield from (Query("b", t, 0, b, c) for b, c, t in product(range(4), range(2), range(9)))
    yield from (Query("a", t, 0, b, c) for b, c in product(range(4), repeat=2) for t in range(b * c + 2))
    yield from (Query("x", t, 0, b, c) for t, b, c in product(range(1, 4), range(3), range(3)))


SMALL: Final = (*(Query("c", t, 0, 2, 2) for t in range(8)), *(Query("w", t, 1, 2, 1) for t in range(6)), *(Query("b", t, 0, 2, 0) for t in range(8)),
                *(Query("a", t, 0, 2, 2) for t in range(0, 5, 2)), *(Query("x", t, 0, 2, 1) for t in range(1, 3)))


def digits(q: Query, some: str) -> Iterator[str]:
    yield from ("".join(d) for d in product(some, repeat=len(keys_of(q))))


Asked = tuple[Query, str, int, int]
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


@cache
def grid() -> tuple[Asked, ...]:
    def of(q: Query, budgets: tuple[int, ...], fuels: range | tuple[int, ...], ways: str) -> Iterator[Asked]:
        yield from ((q, way, k, fuel) for k in budgets for fuel in fuels for way in ways if way != "c" or q.name != "b")
    asked: list[Asked] = []
    for q in queries():
        asked += of(q, (0, 1, 2, 20), range(len(keys_of(q)) + 2), "".join(WAYS))
        asked.append((q, "w", 0, 0))
    for q in SMALL:
        for preset in digits(q, "012"):
            now = replace(q, preset=preset)
            asked += of(now, (1, 20), range(len(keys_of(q)) + 1), "cPplio")
            asked.append((now, "w", 0, 0))
        for preset in digits(q, "12"):
            asked += of(replace(q, preset=preset, how="r"), (1, 20), (0, 1, 2, 5), "cPlo")
            asked += of(replace(q, preset=preset, how="s"), (1, 20), (0, 1, 2, 5), "PpIL")
    return tuple(asked)


def differing(program: wide.counting.Program) -> list[tuple[Asked, str]]:
    parts = [grid()[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda n: program.ask([q.text(way, k, m) for q, way, k, m in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    return [(one, line) for part, lines in zip(parts, got, strict=True) for one, line in zip(part, lines, strict=True) if line != wanted(one)]


@cache
def wanted(asked: Asked) -> str:
    return printed(*asked)


NAMES: Final = {"c": "change", "w": "wider", "b": "bundle, a dependent draw", "a": "area, no package", "x": "change, the target drawn"}


def compared(program: wide.counting.Program) -> Iterator[str]:
    if bad := differing(program):
        (q, *rest), line = bad[0]
        fail(f"{len(bad)} replies differ, the first for {q.text(*rest)}: expected {wanted(bad[0][0])!r}, got {line!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    ways = Counter(way for _, way, *_ in grid())
    yield f"compared: {len(grid())} requests, {sum(q.how == '-' and bool(q.preset.strip('0')) for q, *_ in grid())} of them after decisions and {sum(q.how != '-' for q, *_ in grid())} sessions; {len(MALFORMED)} malformed requests refused"
    yield "by way: " + ", ".join(f"{words} {ways[way]}" for way, words in WAYS.items())
    yield "one reply each, by arguments, decisions, budget and fuel"
    yield "query | all | path refused | unknown to Client | to Improved | to the proposal | of these the search ends"
    rows: dict[tuple[str, bool], Counter[str]] = {}
    for q, way, k, fuel in grid():
        if way != "P" or q.how != "-":
            continue
        row = rows.setdefault((q.name, bool(q.preset)), Counter())
        row["all"] += 1
        row["refused"] += way_of(q) == "r"
        for c in "LIP":
            row[c] += status(q, c, k, fuel) == "u"
        row["ends"] += status(q, "P", k, fuel) == "u" and reference(q, fuel).status == "e"
    for (name, preset), row in rows.items():
        yield f"{NAMES[name]}{', after decisions' if preset else ''} | " + " | ".join(str(row[c]) for c in ("all", "refused", *"LIP", "ends"))


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "small": (Query("c", 3, 0, 4, 2), 8, 4),
    "nothing pays, cut": (Query("w", 90, 20, 40, 20), 8, 40),
    "some answers, cut": (Query("w", 75, 20, 40, 20), 8, 40),
    "some answers, ends": (Query("w", 75, 20, 40, 20), 8, 80),
    "long, nothing pays": (Query("c", 300, 0, 120, 60), 8, 120),
    "one draw decided": (Query("w", 90, 20, 40, 20, "1"), 8, 15),
    "30 decisions, cut": (Query("c", 90, 0, 60, 30, "2" * 30), 8, 40),
    "a dependent draw": (Query("b", 200, 0, 12, 6), 8, 12),
    "no package": (Query("a", 60, 0, 40, 20), 8, 50),
    "the target drawn": (Query("x", 20, 0, 20, 10), 8, 40)}
SESSIONS: Final = {
    "5 decisions": (Query("c", 90, 0, 40, 20, "2" * 5), 8, 30),
    "20 decisions": (Query("c", 90, 0, 40, 20, "2" * 20), 8, 30),
    "20 decisions, answers": (Query("c", 55, 0, 40, 20, "2" * 20), 8, 30),
    "40 decisions, long": (Query("c", 150, 0, 60, 30, "2" * 40), 8, 60),
    "5 decisions, no package": (Query("a", 10, 0, 6, 3, "2" * 5), 8, 9)}
SESSION_WAYS: Final = {"rc": "certified, from the start", "rP": "proposal, from the start", "sP": "proposal, one more", "si": "Improved settled, one more", "sl": "Client settled, one more", "ro": "ordinary"}
COUNTED: Final = {"searches": ("CA22O.Use", "made'45'with"), "path": ("CA28O.Way", "through'63'"), "copied": ("CA28O.Preset", "resolve"), "tree": ("CA28O.Preset", "tree'45'after"),
                  "ordinary": ("Kics.Runtime", "search"), "certificate": ("CA28O.Chains", "chain'45'after")}
Job = tuple[str, str]


def request(job: Job) -> Asked:
    case, way = job
    if case in SESSIONS:
        q, budget, fuel = SESSIONS[case]
        return replace(q, how=way[0]), way[1], budget, fuel
    q, budget, fuel = CASES[case]
    return q, way, budget, fuel


JOBS: Final[tuple[Job, ...]] = (*((case, way) for case, (q, *_) in CASES.items() for way in WAYS if way != "c" or q.name != "b"), *product(SESSIONS, SESSION_WAYS))


def tables(cells: dict[Job, str], first: Callable[[str], str] = lambda case: "") -> Iterator[str]:
    for cases, ways in ((CASES, WAYS), (SESSIONS, SESSION_WAYS)):
        yield "case | " + " | ".join(ways.values())
        for case in cases:
            yield f"{case}{first(case)} | " + " | ".join(cells.get((case, way), "") for way in ways)


def counted(program: wide.counting.Program) -> Iterator[str]:
    def one(job: Job) -> dict[str, int]:
        q, *rest = request(job)
        text = q.text(*rest)
        file = program.path.parent / f"{job[0]}-{job[1]}.tix".replace(" ", "-")
        if (got := program.ask([text], file)[0]) != wanted((q, *rest)):
            fail(f"{text}: the program prints {got[:200]!r}; expected {wanted((q, *rest))[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(JOBS, pool.map(one, JOBS), strict=True))
    for job, work in done.items():
        q, way, budget, fuel = request(job)
        presets = [q.preset[:n] for n in range(1, len(q.preset) + 1)] if q.how != "-" else [q.preset]
        now = [replace(q, preset=preset, how="-") for preset in presets]
        unknown = [one for one in now if q.hinted and way != "o" and pruned(one, budget, fuel, way not in "Ll").status == "u"]
        want = {"searches": len(now) if q.hinted and way != "o" else 0, "path": len(unknown) if way in "Ppc" else 0, "certificate": 0}
        again = way == "o" or not q.hinted or way in "il" and unknown or way == "p" and any(way_of(one) == "r" for one in unknown)
        if way == "c":
            want["path"] = 0
        if any(work[what] != n for what, n in want.items()) or (work["ordinary"] > 0) != bool(again) or (work["copied"] > 0) != (q.hinted and way != "o" and (bool(q.preset) or way == "c")):
            fail(f"{job}: counted {work}, but the account has {want}, ordinary: {bool(again)}")
    yield "searches with a solver / paths tried / numbers' nodes copied / tree nodes copied / calls of the ordinary search / certificates made"
    yield from tables({job: " / ".join(map(str, work.values())) for job, work in done.items()}, lambda case: f", {reference(CASES[case][0], CASES[case][2]).status}" if case in CASES else "")


# ---------------------------------------------------------------------------------------------------------------------
# Wrong programs. Only the definitions are changed; no proof is part of the program.

FAULTS: Final = (
    ("a refused path is believed", "if-good (inr _) w = w", "if-good (inr _) w = it-is cut"),
    ("a good path isn't used", "if-good (inl _) w = it-is cut", "if-good (inl _) w = w"),
    ("a good path means the search ends", "if-good (inl _) w = it-is cut", "if-good (inl _) w = it-is exhausted"),
    ("an unknown status isn't settled", "settled-by (xs , unknown _) settled = settled", "settled-by (xs , unknown _) settled = outcome xs cut"),
    ("a refused path counts as no hints", "way-by (inr _) = path-refused", "way-by (inr _) = without-hints"),
    ("decisions stay out of the route", "taken δ@(_ ∷ _) r = route-after δ r", "taken δ@(_ ∷ _) r = r"),
    ("decisions stay out of the tree", "taken-tree δ@(_ ∷ _) T = tree-after δ T", "taken-tree δ@(_ ∷ _) T = T"),
    ("settling with one unit of fuel less", "whole plain           T = search m [] T", "whole plain           T = search (less m) [] T\n    where\n    less : Nat → Nat\n    less zero    = zero\n    less (suc m) = m"))


def changed(root: Path, file: str, *edits: tuple[str, str]) -> None:
    module = root / "clients" / file
    text = module.read_text()
    for part, instead in edits:
        if text.count(part) != 1:
            fail(f"{file} doesn't have this once: {part}")
        text = text.replace(part, instead)
    module.write_text(text)


def faults() -> None:
    for asked in grid():
        wanted(asked)

    def one(root: Path, fault: tuple[str, str, str]) -> str:
        what, part, instead = fault
        changed(root, "CA29Q/Proposal.agda", (part, instead))
        path = compiled(root)
        if path is None:
            return f"{what} | Agda refuses the program"
        bad = differing(wide.counting.Program(path, root))
        return f"{what} | {len(bad)}" + (f" | {bad[0][0][0].text(*bad[0][0][1:])}" if bad else "")
    with tempfile.TemporaryDirectory() as name:
        right = Path(name) / "right"
        path = build(right)
        print(f"nothing is changed | {len(differing(wide.counting.Program(path, right)))}", flush=True)
        # A copy with what was compiled already, so that only the changed module is compiled again
        roots = [shutil.copytree(right, Path(name) / str(n)) for n in range(len(FAULTS))]
        with ThreadPoolExecutor(4) as pool:
            for line in pool.map(one, roots, FAULTS):
                print(line, flush=True)


def erased() -> None:
    """The certificate becomes a postulate, which stops the program when it is looked at. Then a program that does look at it."""
    asks = [job for job in JOBS if request(job)[1] == "c"]

    def one(root: Path, given: str) -> str:
        copy(root)
        for file in (*(root / "clients" / "CA28O").glob("*.agda"), *(root / "clients" / "CA29Q").glob("*.agda"), root / "ca29q" / "Main.agda"):
            file.write_text(file.read_text().replace("--safe ", ""))
        changed(root, "CA28O/Chains.agda", ("open import Kics.Base\n", "open import Kics.Base\nopen import Agda.Builtin.Strict using (primForce)\n"),
                ("  -- What a user of a chain runs\n", "  postulate lost : (δ : Decisions) → Through-route (route-after δ (route o s γ))\n\n"),
                ("ask-certified-after k m o s γ δ (chain-after δ)", given))
        program = compiled(root) or fail("the copy isn't compiled")
        ends: Counter[str] = Counter()
        for job in asks:
            q, *rest = request(job)
            done = subprocess.run([program], input=q.text(*rest) + "\n", capture_output=True, text=True)
            ends["right" if done.stdout == wanted((q, *rest)) + "\n" else "stopped: postulate evaluated" if "postulate evaluated" in done.stderr else "other"] += 1
        return ", ".join(f"{n} {end}" for end, n in ends.items())
    uses = {"not looked at": "ask-certified-after k m o s γ δ (lost δ)", "looked at first": "primForce (lost δ) λ c → ask-certified-after k m o s γ δ c"}
    with tempfile.TemporaryDirectory() as name, ThreadPoolExecutor(2) as pool:
        for what, line in zip(uses, pool.map(one, (Path(name) / "a", Path(name) / "b"), uses.values()), strict=True):
            print(f"{what}: {line}")


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

def measure(program: Path, samples: int, raw: Path) -> None:
    startup = (Query("c", 0, 0, 0, 0), "o", 0, 0)
    turns: list[tuple[Job, Asked]] = [(("startup", ""), startup), *((job, request(job)) for job in JOBS)]
    for _, asked in turns:
        wanted(asked)
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job, asked in turns if turn % 2 else reversed(turns):
                sample = wide.timing.run(program, asked[0].text(*asked[1:]))
                if sample is None or sample.output != wanted(asked) + "\n":
                    fail(f"{job}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, *job, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(JOBS)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[Job, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)

    def cell(rows: list[dict[str, str]]) -> str:
        times = [1000 * float(row["elapsed s"]) for row in rows]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}"
    print(f"ms: median (range); allocated MB\nstartup: {cell(timed.pop(('startup', '')))}")
    print("\n".join(tables({job: cell(rows) for job, rows in timed.items()})))


def memory(program: Path) -> None:
    peak = landed("ca13b").peak

    def one(job: Job) -> str:
        q, *rest = request(job)
        _, of = peak(program, q.text(*rest), wanted((q, *rest)) + "\n", "-G1", "-A256k", "-F0.1")
        return f"{float(of['max_bytes_used']) / 1e6:.2f}"
    print("live MB, sampled by many collections, not timed\n" + "\n".join(tables({job: one(job) for job in JOBS})))


# ---------------------------------------------------------------------------------------------------------------------

def copy(root: Path) -> None:
    for part in ("src", "clients", "ca29q"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))


def compiled(root: Path, *flags: str) -> Path | None:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca29q", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        return None
    return root / "out" / "Main"


def build(root: Path, *flags: str) -> Path:
    copy(root)
    return compiled(root, *flags) or fail("the driver is not compiled")


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["fault"]:
            faults()
        case ["erased"]:
            erased()
        case ["memory"]:
            with tempfile.TemporaryDirectory() as name:
                memory(build(Path(name), "-rtsopts"))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name), "-rtsopts"), int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca29q" / ".hpc")
                report = "\n".join([*counted(program), "", *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
