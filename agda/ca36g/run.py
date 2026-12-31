#!/usr/bin/env python3
"""Step CA36G: CA35G's agenda without the triples that have an empty pair, from a table that holds only what is asked for, compiled. The program
prints both agendas and the limits after each triple. An account that lists the tuples of each block builds the sparse agenda again, from the
forests and with a dictionary, and works out each limit from the triples that are done. Then the prefixes of both agendas are compared by the
triples that need a solve, and the work is counted and timed, the table apart from the rest (doc/reports/REPORT-CA36G.md).
Run by hand; the study's check covers agda/clients/CA36G and agda/test/refused/CA36G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36g/run.py check'   answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36g/run.py record'  the same, but write agda/ca36g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36g/run.py time'    times: a warm-up and 7 rounds; writes times.txt and raw.csv

The blocks, the requests and the account of the forests are those of agda/ca35g/run.py and what it loads. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import importlib.util
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from itertools import accumulate, combinations
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca36g"
ROUNDS: Final = 7

type Pairs = tuple[tuple[int, int], ...]
type Three = frozenset[int]


class Request(Protocol):
    @property
    def blocks(self) -> tuple[object, ...]: ...
    @property
    def positions(self) -> int: ...
    @property
    def terms(self) -> tuple[Pairs, ...]: ...
    def text(self, engine: str) -> str: ...


class Plan(Protocol):
    members: tuple[int, ...]
    parents: tuple[int | None, ...]


class Account(Protocol):
    def mass(self, terms: Sequence[Pairs], members: Sequence[int]) -> int: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca35g_run", HERE / "ca35g" / "run.py")
assert _spec and _spec.loader
rising = importlib.util.module_from_spec(_spec)
sys.modules["ca35g_run"] = rising
_spec.loader.exec_module(rising)

forests = rising.forests
small_requests: Callable[[random.Random], Iterator[Request]] = rising.small_requests
crowded: Callable[[random.Random], Iterator[Request]] = rising.crowded
apart: Callable[[int, int], Request] = rising.apart
account: Callable[[Request, str], tuple[Account, dict[str, str], Plan, list[Plan]]] = rising.account
asked_by: Callable[[Plan], list[Three]] = rising.asked_by
dense_agenda: Callable[[Request, str, Plan, Sequence[Plan]], list[Three]] = rising.agenda
make_request: Callable[[tuple[object, ...], tuple[int, ...], int, tuple[Pairs, ...]], Request] = forests.request
lows: Callable[[Request, Account, Sequence[Three], Plan, Sequence[Plan]], list[list[int]]] = rising.lows
with_budget: Callable[[str, str, int], str] = rising.with_budget


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36g: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# More blocks

def everywhere(positions: int, size: int) -> Request:
    """Blocks without a condition: no pair is empty."""
    return make_request(tuple(forests.blocks_of.Block(positions, tuple(range(positions)), ()) for _ in range(size)), (0,) * size, positions, forests.sums.terms_of(positions, 2))


def two_by_two(positions: int, size: int) -> Request:
    """Blocks 2i and 2i+1 have the value i in the first positions, and the second of them has a condition more. All other pairs are empty."""
    of, code = forests.blocks_of, max(1, ((size + 1) // 2 - 1).bit_length())
    assert code < positions
    blocks = tuple(of.Block(positions, tuple(range(positions)), (*(of.Fixed(positions - 1 - k, i // 2 >> k & 1) for k in range(code)), *((of.Fixed(0, 0),) if i % 2 else ()))) for i in range(size))
    return make_request(blocks, (0,) * size, positions, forests.sums.terms_of(positions, 2))


# ---------------------------------------------------------------------------------------------------------------------
# The account of the sparse agenda

def can_have_mass(r: Request, made: Account, three: Three) -> bool:
    return all(made.mass(r.terms, pair) > 0 for pair in combinations(sorted(three), 2))


def sparse_agenda(r: Request, made: Account, shared: Plan, own: Sequence[Plan]) -> dict[Three, list[int]]:
    """Each triple that a forest asks for, with how often each forest does. A dictionary keeps the order in which they come first."""
    found: dict[Three, list[int]] = {}
    for number, plan in enumerate((shared, *own)):
        for three in asked_by(plan):
            if can_have_mass(r, made, three):
                found.setdefault(three, [0] * (1 + len(own)))[number] += 1
    return found


def read_items(r: Request, printed: str) -> list[tuple[Three, list[int]]]:
    size, width = len(r.blocks), 4 + len(r.terms)
    numbers = list(map(int, printed.split()))
    items = [numbers[i:i + width] for i in range(0, len(numbers), width)]
    if any(len(i) != width or not i[0] < i[1] < i[2] for i in items):
        fail(f"{r.text('m')}: a triple isn't in order: {items}")
    return [(frozenset(size - 1 - place for place in i[:3]), i[3:]) for i in items]


def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca36g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={'-fhpc' if counting else '-rtsopts'}", "Main.agda"], cwd=root / "ca36g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = forests.blocks_of.Program(root / "out" / "Main", root / "ca36g" / ".hpc")
    return made


def compared(program: Program) -> list[str]:
    every = program.path.parent / "all.tix"
    rng = random.Random(36)
    asked = [*small_requests(random.Random(34)), *crowded(random.Random(35)), *(apart(p, n) for p in (2, 3) for n in range(8)), *(everywhere(2, n) for n in range(8)), *(two_by_two(4, n) for n in range(9))]
    seen = Counter[str]()
    sums = Counter[str]()
    plans, dense_items, dense_traces, items, traces = (program.ask([r.text(engine) for r in asked], every) for engine in "pntms")
    budgets: list[tuple[str, str]] = []
    for r, plan_text, dense_text, dense_trace, items_text, trace in zip(asked, plans, dense_items, dense_traces, items, traces, strict=True):
        made, want, shared, own = account(r, plan_text)
        dense = dense_agenda(r, dense_text, shared, own)
        model = sparse_agenda(r, made, shared, own)
        order = list(model)
        if read_items(r, items_text) != list(model.items()):
            fail(f"{r.text('m')}: the program prints {items_text}; expected {model}")
        kept = [can_have_mass(r, made, three) for three in dense]
        if [three for three, keep in zip(dense, kept, strict=True) if keep] != order:
            fail(f"{r.text('m')}: this isn't CA35G's agenda without the triples that have an empty pair")
        first = sum(uses[0] > 0 for uses in model.values())
        added = list(map(sum, lows(r, made, order, shared, own)))
        top, whole = int(want["v"]), int(want["b"].split()[0])
        text = " ".join(map(str, [first, len(order), top, 1, *added]))
        if trace != text:
            fail(f"{r.text('s')}: the program prints {trace}; expected {text}")
        # Prefix by prefix. After g triples of the dense agenda, `paid[g]` have needed a solve that can give something.
        dense_lows = list(map(int, dense_trace.split()))[4:]
        paid = [0, *accumulate(map(int, kept))]
        if any(dense_lows[g] != added[paid[g]] for g in range(len(dense) + 1)):
            fail(f"{r.text('s')}: a prefix of the dense agenda has another limit: {dense_lows}, {added}")
        if added != sorted(added) or added[-1] != whole or not whole <= int(want["e"]) <= top:
            fail(f"{r.text('s')}: the limits don't rise to CA34G's: {added}, {want}")
        g = rng.randrange(len(order) - first + 3)
        done = min(first + g, len(order))
        budgets += [(with_budget(r.text("x"), "S", g), f"{added[done]} {top} {done} {len(order) - done}"), (with_budget(r.text("x"), "S", 10**12), f"{whole} {top} {len(order)} 0"),
                    (r.text("a"), f"{added[0]} {top} 0 {len(order)}"), (r.text("k"), f"{added[0]} {top} {2 * len(r.blocks)}")]
        sums["asked"] += len(dense)
        sums["kept"] += len(order)
        sums["kept without a mass"] += sum(made.mass(r.terms, sorted(three)) == 0 for three in order)
        seen["the dense agenda isn't empty"] += len(dense) > 0
        seen["  nothing in it has an empty pair"] += len(order) == len(dense) > 0
        seen["  everything in it has one, so the sparse agenda is empty"] += len(order) == 0 < len(dense)
        seen["  some have one and some don't"] += 0 < len(order) < len(dense)
        if added[-1] > added[0]:
            last, dense_last = added.index(whole), dense_lows.index(whole)
            seen["the lower limit rises"] += 1
            seen["  the last triple of the sparse agenda raises it"] += last == len(order)
            seen["    and is not the last one of the dense agenda"] += last == len(order) and dense_last < len(dense)
            sums["until the last rise, dense"] += dense_last
            sums["until the last rise, sparse"] += last
    for (text, answer), got in zip(budgets, program.ask([t for t, _ in budgets], every), strict=True):
        if got != answer:
            fail(f"{text}: the program prints {got}; expected {answer}")
    whole_text = next(r for r in asked if len(r.terms) == 2 and r.positions).text("s")
    malformed = ["s", "m", "a", "k", "S", "S 1", whole_text.rsplit(" ", 1)[0], f"{whole_text} 1", f"z{whole_text[1:]}", with_budget(whole_text, "S", 1) + " 1"]
    if refused := [(a, got) for a, got in zip(malformed, program.ask(malformed, every), strict=True) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} families of blocks with up to 4 terms: the sparse agenda, the limits after each of its triples, the limit after each prefix of CA35G's agenda, and two budgets for each family",
            *(f"  {name}: {n}" for name, n in seen.items()),
            f"triples: CA35G's agendas have {sums['asked']}, the sparse ones {sums['kept']}; of these, {sums['kept without a mass']} have no mass although each pair has one",
            f"until the last rise, all families together: {sums['until the last rise, dense']} triples of CA35G's agenda, {sums['until the last rise, sparse']} of the sparse one, and {sums['until the last rise, dense'] - sums['until the last rise, sparse']} that are free",
            f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger families

def families() -> Iterator[tuple[str, Request]]:
    yield "30 blocks, no pair empty", everywhere(6, 30)
    yield "30 blocks, only pairs share tuples", two_by_two(6, 30)
    yield "30 blocks in different terms, 4 positions", apart(4, 30)
    yield "30 blocks in different terms, 8 positions", apart(8, 30)
    yield "60 blocks in different terms, 4 positions", apart(4, 60)


EXPLAINED: Final = ("Ways: k the masses of blocks and pairs, the forests and the limits before any triple, without an agenda; 0 the same with CA35G's agenda, but no triple solved; a with the sparse agenda, no triple solved; B all: CA35G's agenda and all its triples; S all: the sparse agenda and all its triples. "
                    "So 0 less k, and a less k, is the table with its agenda, and B all less 0, and S all less a, is what comes after it")


def loads(program: Program) -> list[tuple[str, str, str, str]]:
    """Family, way, request and answer"""
    every = program.path.parent / "loads.tix"
    found = []
    for name, r in families():
        plan_text = program.ask([r.text("p")], every)[0]
        made, want, shared, own = account(r, plan_text)
        dense, order = dense_agenda(r, program.ask([r.text("n")], every)[0], shared, own), list(sparse_agenda(r, made, shared, own))
        start = sum(lows(r, made, [], shared, own)[0])
        end, top = want["b"].split()[0], want["v"]
        found += [(name, "k", r.text("k"), f"{start} {top} {2 * len(r.blocks)}"), (name, "0", r.text("0"), f"{start} {top} 0 {len(dense)}"), (name, "a", r.text("a"), f"{start} {top} 0 {len(order)}"),
                  (name, "B all", with_budget(r.text("x"), "B", len(dense)), f"{end} {top} {len(dense)} 0"), (name, "S all", with_budget(r.text("x"), "S", len(dense)), f"{end} {top} {len(order)} 0")]
    return found


def curves(program: Program) -> list[str]:
    every = program.path.parent / "curves.tix"
    lines = ["the lower limit after so many triples, only where it rises. For CA35G's agenda, in brackets, how many of these triples have no empty pair:"]
    for name, r in families():
        made, _, shared, own = account(r, program.ask([r.text("p")], every)[0])
        dense = dense_agenda(r, program.ask([r.text("n")], every)[0], shared, own)
        paid = [0, *accumulate(int(can_have_mass(r, made, three)) for three in dense)]
        for engine, title in ("t", "CA35G's"), ("s", "sparse"):
            _, whole, top, _, *after = map(int, program.ask([r.text(engine)], every)[0].split())
            shown = [(g, low) for g, low in enumerate(after) if g == 0 or low > after[g - 1]]
            rises = ", ".join(f"{g}{f' ({paid[g]})' if engine == 't' else ''}: {low}" for g, low in (shown if len(shown) <= 8 else shown[:4] + shown[-4:]))
            lines.append(f"{name}; {title}: {whole} triples; {len(shown) - 1} rises{', the first and last ones' if len(shown) > 8 else ''}; {rises}; upper limit {top}")
    return lines


COUNTED: Final = (("CA34G.Forests", "masses"), ("CA13H.Store", "tell"), ("CA35G.Refining", "at'45'three"), ("CA35G.Refining", "at'45'two"), ("CA35G.Refining", "at'45'one"),
                  ("CA36G.Sparse", "empty'45'pair"), *(("CA36G.Sparse", f"{act}'45'{many}") for act in ("put", "found") for many in ("three", "two", "one")), ("CA34G.Forests", "pair'45'at"), ("CA35G.Refining", "add'45'to"))


def counted(program: Program, every: list[tuple[str, str, str, str]]) -> list[str]:
    lines = ["what one request enters: blocks and joint blocks solved (masses), conditions told to the store (tell), steps to a place in the table of CA35G's agenda (at-three, at-two, at-one), pairs that are looked at (empty-pair),",
             "steps in the sparse table to change a place (put-) and to read one (found-), readings of the masses of pairs with their steps (pair-at), and rows that a triple is added to (add-to)", EXPLAINED,
             "family; way | answer | " + " | ".join(f.replace("'45'", "-") for _, f in COUNTED)]
    for name, way, text, want in every:
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{name}, {way}: {answer}; expected {want}")
        lines.append(f"{name}; {way} | {answer} | " + " | ".join(str(program.functions(counts, module).get(f, 0)) for module, f in COUNTED))
    return lines


HEADER: Final = ("family", "way", "round", "milliseconds")


def timed(program: Program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*loads(program), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, answer: str) -> float:
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=text, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if done.stdout.splitlines() != ([answer] if text else []):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for name, way, text, answer in random.Random(number).sample(every, len(every)):
            taken = once(text, answer)
            if number >= 0:
                raw.append((name, way, number, taken))

    def measured(text: str, *options: str) -> dict[str, str]:
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", *options, "-RTS"], input=text, capture_output=True, text=True, check=True)
        return dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))

    medians = {(name, way): statistics.median(t for a, b, _, t in raw if (a, b) == (name, way)) for name, way, _, _ in every}
    allocated = {(name, way): int(measured(text)["bytes allocated"]) for name, way, text, _ in every}
    lines = [f"milliseconds for one request in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; no run took longer than 600 s; bytes allocated; and the most live data, from a further run with a complete collection after each 64 kB (+RTS -A64k -G1).", EXPLAINED, "family; way | time | allocated | live"]
    for name, way, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (name, way)]
        lines.append(f"{name}; {way} | {medians[name, way]:.2f} ({min(times):.2f} to {max(times):.2f}) | {allocated[name, way]} | {measured(text, '-A64k', '-G1')['max_bytes_used']}")
    lines.append("the table with its agenda, and what comes after it: differences of the medians in ms, and of the bytes allocated")
    lines.append("family | table, CA35G's | table, sparse | after it, CA35G's | after it, sparse")
    for name, _ in families():
        parts = [(name, a, b) for a, b in (("0", "k"), ("a", "k"), ("B all", "0"), ("S all", "a"))]
        lines.append(f"{name} | " + " | ".join(f"{medians[f, a] - medians[f, b]:.2f}, {allocated[f, a] - allocated[f, b]}" for f, a, b in parts))
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        if command == "time":
            load = os.getloadavg()[0]
            text, raw = timed(program)
            text = f"processors {os.cpu_count()}, load before {load:.2f}\n{text}"
            (STUDY / "times.txt").write_text(text)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([HEADER, *raw])
            print(text, end="")
            return
        report = "\n".join([*compared(program), *curves(program), *counted(program, loads(program))]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
