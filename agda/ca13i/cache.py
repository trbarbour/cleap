#!/usr/bin/env python3
"""Step CA13I: its modules from no interface files, and its cache against an independent account
(doc/reports/REPORT-CA13I.md). Run by hand; the study's check covers agda/clients/CA13I and agda/test/refused/CA13I only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca13i/cache.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca13i/cache.py compare'    the comparison and the wrong caches
    nix-shell agda/toolchain.nix --run 'python3 agda/ca13i/cache.py roots'      the modules, what they reach, the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca13i/cache.py record'     as `roots`, but write agda/ca13i/closure.txt

`compare` draws graphs with shared parts at random from a fixed seed, and for each a row of requests that go to one table:
different fuels, and states that differ in order, in older decisions of a key, in keys that the tree doesn't have, or in one
that it has. The expected results come from CA11E's account, which looks at whole paths and knows no cache. The expected
counts come from a model of the cache here. Agda must compute both. Works on copies without the Cubical library. Needs
`agda` of the study's pin on the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import (KEYS, OPTIONS, Choice, Fail, Path_, Ret, Start, Tree, account, agda, agda_list, begun, consistent,  # noqa: E402
                    equation, leaves, text)

ROOTS: Final = ("Keys", "Replay", "Cache", "Controls")
SEED: Final = 13
GRAPHS: Final = 60
REQUESTS: Final = 6


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca13i: {message}")


def ensure(holds: bool, message: str) -> None:
    if not holds:
        fail(message)


def accept(root: Path, *arguments: str) -> None:
    accepted, said = agda(root, *arguments)
    ensure(accepted, f"{arguments[-1]} is not accepted: {said[-3000:]}")


# ---------------------------------------------------------------------------------------------------------------------
# Graphs, and what they stand for

@dataclass(frozen=True)
class Branch:
    key: str
    left: int                     # places in the graph, both after the branch's own
    right: int


Def = Ret | Fail | Branch
Graph = tuple[Def, ...]
Request = tuple[int, Start]       # the fuel, and the decisions with the newest first
FAILS: Final = Fail()


def unfolded(graph: Graph, place: int = 0) -> Tree:
    if place >= len(graph):       # a reference past the end fails, as in Agda
        return FAILS
    match graph[place]:
        case Branch(key, left, right):
            return Choice(key, unfolded(graph, left), unfolded(graph, right))
        case leaf:
            return leaf


def keys_of(tree: Tree) -> frozenset[str]:
    match tree:
        case Choice(key, left, right):
            return keys_of(left) | keys_of(right) | {key}
        case _:
            return frozenset()


def newest(state: Start) -> Start:
    """Without the older decisions of a key. CA11E's account wants each key once."""
    return tuple((key, side) for n, (key, side) in enumerate(state) if key not in {other for other, _ in state[:n]})


def graph_text(graph: Graph) -> str:
    def one(place: int, given: Def) -> str:
        match given:
            case Branch(key, left, right):
                return f"branch {KEYS[key]} {left - place - 1} {right - place - 1}"
            case Ret(v):
                return f"leaf {v}"
            case Fail():
                return "none"
    return agda_list([one(place, given) for place, given in enumerate(graph)])


# ---------------------------------------------------------------------------------------------------------------------
# A model of the cache, which can be made wrong in one respect. An entry's key is a set here, and the results are lists
# of values with a flag. It is not a transcription of the Agda search: the state is a mapping and the table one dictionary.

Result = tuple[tuple[int, ...], bool]                    # the values from the left, and whether all of the tree was seen
Seen = frozenset[tuple[str, bool]]


@dataclass
class Model:
    graph: Graph
    fuel_kept: bool = True                               # False: an entry serves every fuel
    right_kept: bool = True                              # False: the keys on the right of a choice are left out
    table: dict[tuple[int, int, Seen], Result] = field(default_factory=dict)
    hits: int = 0
    misses: int = 0
    lookups: int = 0
    met: int = 0

    def support(self, place: int) -> frozenset[str]:
        if self.right_kept:
            return keys_of(unfolded(self.graph, place))
        given = self.graph[place] if place < len(self.graph) else FAILS
        return self.support(given.left) | {given.key} if isinstance(given, Branch) else frozenset()

    def ask(self, place: int, fuel: int, state: dict[str, bool]) -> Result:
        if place >= len(self.graph):
            return (), True
        support = self.support(place)
        entry = (place, fuel if self.fuel_kept else 0, frozenset((key, side) for key, side in state.items() if key in support))
        self.lookups += len(support)
        self.met += sum(at == place for at, _, _ in self.table)
        if entry in self.table:
            self.hits += 1
            return self.table[entry]
        self.misses += 1
        self.table[entry] = found = self.compute(place, fuel, state)
        return found

    def compute(self, place: int, fuel: int, state: dict[str, bool]) -> Result:
        match self.graph[place]:
            case Ret(v):
                return (v,), True
            case Fail():
                return (), True
            case Branch(key, left, right):
                self.lookups += 1
                if key in state:
                    return self.ask(right if state[key] else left, fuel, state)
                if fuel == 0:
                    return (), False
                first, all_first = self.ask(left, fuel - 1, {**state, key: False})
                second, all_second = self.ask(right, fuel - 1, {**state, key: True})
                return first + second, all_first and all_second

    def answer(self, request: Request) -> str:
        fuel, state = request
        values, everything = self.ask(0, fuel, dict(newest(state)))
        return f"outcome {agda_list([str(v) for v in values])} {'exhausted' if everything else 'cut'}"

    def tally(self) -> str:
        return f"tally {self.hits} {self.misses} {self.lookups} {self.met}"


def expected(tree: Tree, request: Request) -> str:
    fuel, state = request
    return account(tree, newest(state)).result(fuel, False)


# ---------------------------------------------------------------------------------------------------------------------
# What a trace holds, by paths: the decisions that weren't there at the start, newest first, and the fuel that is left

def trace_result(tree: Tree, request: Request) -> str:
    fuel, state = request
    start = newest(state)
    before = {key for key, _ in start}

    def made(path: Path_) -> Path_:
        return tuple(reversed(newest(tuple(step for step in path if step[0] not in before))))
    ways = [(made(path), leaf) for path, leaf in leaves(tree) if consistent(path, start)]
    found = [f"trace {leaf.value} {begun(log)} {fuel - len(log)}" for log, leaf in ways if isinstance(leaf, Ret) and len(log) <= fuel]
    return f"outcome {agda_list(found)} {'exhausted' if all(len(log) <= fuel for log, _ in ways) else 'cut'}"


def followed(tree: Tree, then: Callable[[int], Tree]) -> Tree:
    match tree:
        case Ret(v):
            return then(v)
        case Choice(key, left, right):
            return Choice(key, followed(left, then), followed(right, then))
        case Fail():
            return tree


# ---------------------------------------------------------------------------------------------------------------------
# The samples

@dataclass(frozen=True)
class Sample:
    graph: Graph
    requests: tuple[Request, ...]
    continuation: tuple[Tree, Tree]                      # after the value 0, and after any other


def drawn(random_: random.Random) -> Sample:
    size = random_.randrange(4, 9)

    def later(place: int) -> int:                        # mostly the next one or the one after, so that parts are shared
        return min(place + random_.choice((1, 1, 1, 2, 2, 3)), size)
    leaf: Callable[[], Def] = lambda: Fail() if random_.random() < 0.2 else Ret(random_.randrange(3))
    graph: Graph = tuple(Branch(random_.choice("abc"), later(place), later(place)) if place < size - 3 else leaf() for place in range(size))

    def state() -> list[tuple[str, bool]]:
        return [(random_.choice("abcd"), random_.random() < 0.5) for _ in range(random_.choice((0, 1, 2, 3)))]
    first = state()
    # The same decisions of each key in another order, with one on `d`, which no tree has, and an older one that is shadowed.
    shuffled = list(newest(tuple(first)))
    random_.shuffle(shuffled)
    again = [("d", random_.random() < 0.5), *shuffled, *((key, not side) for key, side in shuffled[:1])]
    fuel = random_.randrange(1, 4)
    requests: list[Request] = [(fuel, tuple(first)), (fuel, tuple(again)), (fuel + 1, tuple(first))]
    if shuffled:
        key, side = shuffled[0]
        requests.append((fuel, ((key, not side), *first)))
    while len(requests) < REQUESTS:
        requests.append((random_.randrange(4), tuple(state())))

    def small() -> Tree:
        return Choice(random_.choice("abcd"), Ret(random_.randrange(3)), Choice(random_.choice("abcd"), Ret(4), Ret(5)))
    return Sample(graph, tuple(requests), (small(), small()))


def sampled() -> list[Sample]:
    random_ = random.Random(SEED)
    return [drawn(random_) for _ in range(GRAPHS)]


HEAD: Final = OPTIONS + """

-- Written by agda/ca13i/cache.py.
module Compared where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay
open import CA13I.Cache

-- A row of requests to one table
row : (g : Graph Nat) → List (Nat × Decisions) → Cache g → Tally → List (Outcome Nat) × Tally
row g []             c w = [] , w
row g ((n , δ) ∷ rs) c w = shareᴸ (ask g c w 0 n δ) λ r → shareᴸ (row g rs (cache r) (spent r)) λ s → fst (found r) ∷ fst s , snd s

table : (g : Graph Nat) → List (Nat × Decisions) → List (Outcome Nat) × Tally
table g rs = row g rs (empty g) none-yet

after : Tree Nat → Tree Nat → Nat → Tree Nat
after t u zero    = t
after t u (suc _) = u

"""


def table(sample: Sample, results: list[str], tally: str) -> str:
    asked = agda_list([f"({fuel} , {begun(state)})" for fuel, state in sample.requests])
    return equation(f"table {graph_text(sample.graph)} {asked}", f"({agda_list(results)} , {tally})")


def traces(sample: Sample) -> str:
    """Traces are made at the first request's state, and are used at the second's, which agrees with it on the tree's keys."""
    tree = unfolded(sample.graph)
    (fuel, old), (_, new) = sample.requests[:2]
    zero, other = sample.continuation
    whole = followed(tree, lambda v: other if v else zero)
    shown = f"(tree {graph_text(sample.graph)} 0)"
    return (equation(f"traced {fuel} {begun(old)} {shown}", trace_result(tree, (fuel, old)))
            + equation(f"replay {begun(new)} (after {text(zero)} {text(other)}) (traced {fuel} {begun(old)} {shown})",
                       expected(whole, (fuel, new))))


def compare(root: Path) -> list[str]:
    samples = sampled()
    lines: list[str] = []
    hits = shared = agreeing = changed = 0
    wrong = {"an entry serves every fuel": 0, "the keys on the right are left out": 0}
    for sample in samples:
        tree = unfolded(sample.graph)
        results = [expected(tree, request) for request in sample.requests]
        model = Model(sample.graph)
        ensure([model.answer(request) for request in sample.requests] == results, f"the model is wrong for {sample}")
        lines += [table(sample, results, model.tally()), traces(sample)]
        hits += model.hits
        shared += len([1 for place in range(1, len(sample.graph))
                       if sum((d.left == place) + (d.right == place) for d in sample.graph if isinstance(d, Branch)) > 1]) > 0
        agreeing += results[0] == results[1]
        changed += len(set(results)) > 1
        for name, bad in zip(wrong, (Model(sample.graph, fuel_kept=False), Model(sample.graph, right_kept=False)), strict=True):
            wrong[name] += [bad.answer(request) for request in sample.requests] != results
    ensure(agreeing == len(samples), "an irrelevant change of the state changed a result")
    ensure(min(hits, shared, changed, *wrong.values()) > 0, f"the samples show too little: {hits} {shared} {changed} {wrong}")
    (root / "made" / "Compared.agda").write_text(HEAD + "".join(lines))
    accept(root, "made/Compared.agda")
    said = [f"samples: {len(samples)} graphs, {shared} with a shared part, {sum(len(s.requests) for s in samples)} requests, {hits} hits",
            f"computed: {sum(line.count('refl') for line in lines)} equations"]
    said += [f"a wrong cache fails on {count} of the graphs: {name}" for name, count in wrong.items()]

    # An account that is wrong in one respect must be refused, or the comparison shows nothing. The graph has a
    # choice on `b` at the right of one on `a`, and is asked for with two fuels, twice in the same way, and with `b` decided.
    graph: Graph = (Branch("a", 1, 2), Ret(0), Branch("b", 3, 4), Ret(1), Ret(2))
    state: Start = (("a", True),)
    sample = Sample(graph, ((0, state), (1, state), (1, state), (1, (("b", True), *state))), (Ret(0), Ret(0)))
    right = Model(graph)
    results = [right.answer(request) for request in sample.requests]
    faults: dict[str, tuple[list[str], str]] = {}
    for name, bad in (("an entry serves every fuel", Model(graph, fuel_kept=False)), ("the keys on the right are left out", Model(graph, right_kept=False))):
        faults[name] = ([bad.answer(request) for request in sample.requests], right.tally())
    faults["a hit is counted as a miss"] = (results, f"tally 0 {right.hits + right.misses} {right.lookups} {right.met}")
    ensure(right.hits > 0, "the graph for the faults has no hit")
    (root / "made" / "Compared.agda").write_text(HEAD + table(sample, results, right.tally()))
    accept(root, "made/Compared.agda")
    for name, (given, tally) in faults.items():
        ensure((given, tally) != (results, right.tally()), f"no fault: {name}")
        (root / "made" / "Compared.agda").write_text(HEAD + table(sample, given, tally))
        accepted, out = agda(root, "made/Compared.agda")
        ensure(not accepted and "[UnequalTerms]" in out, f"not noticed: {name}: {out}")
        said.append(f"noticed: {name}")
    return said


# ---------------------------------------------------------------------------------------------------------------------
# The modules

def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA10D", "CA10E", "CA13I"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA13I", root / "refused" / "CA13I")
    (root / "made").mkdir()
    (root / "ca13i.agda-lib").write_text("name: ca13i\ninclude: src clients refused made\nflags: --safe -W error\n")


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA13I/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA13I.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca13i" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA13I").glob("*.agda"))
    ensure(len(files) > 0, "nothing to refuse")
    for file in files:
        lines = file.read_text().splitlines()
        want, why = (next((line.removeprefix(mark) for line in lines if line.startswith(mark)), "") for mark in ("-- expect: ", "-- because: "))
        ensure(bool(want and why), f"{file.name} doesn't say how it is refused")
        accepted, out = agda(root, str(file.relative_to(root)))
        # The accepted twin stands before the refused declaration, so the error must be in the last line.
        ensure(not accepted and f"[{want}]" in out and why in out and f"{file.name}:{len(lines)}." in out,
               f"{file.name} is not refused as it says: {out}")
    said.append(f"refused as expected: {len(files)}")
    return said


def main() -> None:
    arguments = sys.argv[1:] or ["all"]
    if len(arguments) != 1 or arguments[0] not in ("all", "compare", "roots", "record"):
        fail("give nothing, `compare`, `roots` or `record`")
    asked = arguments[0]

    def isolated(job: Callable[[Path], list[str]]) -> list[str]:
        with tempfile.TemporaryDirectory() as name:
            copy(Path(name))
            return job(Path(name))

    jobs: list[Callable[[Path], list[str]]] = []
    if asked in ("all", "compare"):
        jobs.append(compare)
    if asked != "compare":
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca13i: passed")


if __name__ == "__main__":
    main()
