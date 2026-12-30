#!/usr/bin/env python3
"""Step CA35G: CA34G's limits with a lower limit that rises triple by triple, compiled. The program prints its agenda and the limits after each
triple. An account that lists the tuples of each block builds the agenda again from the forests, as sets, and works out each limit from the
triples that are done. Then the work is counted and timed against solving all triples at once (doc/reports/REPORT-CA35G.md).
Run by hand; the study's check covers agda/clients/CA35G and agda/test/refused/CA35G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35g/run.py check'   answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35g/run.py record'  the same, but write agda/ca35g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35g/run.py time'    times: a warm-up and 7 rounds; writes times.txt and raw.csv

The blocks, the requests and the account of the forests are those of agda/ca34g/run.py and what it loads. Needs `agda` of the study's pin on the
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
from itertools import combinations
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca35g"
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


_spec = importlib.util.spec_from_file_location("ca34g_run", HERE / "ca34g" / "run.py")
assert _spec and _spec.loader
forests = importlib.util.module_from_spec(_spec)
sys.modules["ca34g_run"] = forests
_spec.loader.exec_module(forests)

small_requests: Callable[[random.Random], Iterator[Request]] = forests.small_requests
crowded: Callable[[random.Random], Iterator[Request]] = forests.crowded
apart: Callable[[int, int], Request] = forests.apart
account: Callable[[Request, str], tuple[Account, dict[str, str], Plan, list[Plan]]] = forests.account


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35g: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account: which triples each forest asks for, and the limits from those that are done

def asked_by(plan: Plan) -> list[Three]:
    """Each edge with each member that comes later than both its ends"""
    m = plan.members
    return [frozenset((m[p], m[q], m[later])) for later in range(len(m)) for q in range(later) if (p := plan.parents[q]) is not None]


def with_budget(text: str, engine: str, budget: int) -> str:
    return f"{engine} {budget}{text[1:]}"


def agenda(r: Request, printed: str, shared: Plan, own: Sequence[Plan]) -> list[Three]:
    """The program's agenda. Each triple stands there once, its uses are those of the forests, and it is in the order of the forests."""
    size, width = len(r.blocks), 4 + len(r.terms)
    numbers = list(map(int, printed.split()))
    items = [numbers[i:i + width] for i in range(0, len(numbers), width)]
    names = [frozenset(size - 1 - place for place in item[:3]) for item in items]
    wanted = [Counter(asked_by(plan)) for plan in (shared, *own)]
    if any(len(name) != 3 or not item[0] < item[1] < item[2] for name, item in zip(names, items, strict=True)) or len(set(names)) != len(names):
        fail(f"{r.text('n')}: a triple is there twice, or not in order: {items}")
    if set(names) != set().union(*wanted) or any(item[3:] != [w[name] for w in wanted] for name, item in zip(names, items, strict=True)):
        fail(f"{r.text('n')}: these aren't the triples that the forests ask for: {items}")
    if any(max(w.values(), default=1) > 1 for w in wanted):
        fail(f"{r.text('n')}: a forest asks twice for the same triple")
    firsts = [next(i for i, w in enumerate(wanted) if name in w) for name in names]
    if firsts != sorted(firsts):
        fail(f"{r.text('n')}: a later forest's triple stands before an earlier one's: {firsts}")
    return names


def lows(r: Request, made: Account, order: Sequence[Three], shared: Plan, own: Sequence[Plan]) -> list[list[int]]:
    """After each triple, the lower limit of each term"""
    size = len(r.blocks)
    singles = [sum(made.mass((t,), (i,)) for i in range(size)) for t in r.terms]
    pairs = [sum(made.mass((t,), two) for two in combinations(range(size), 2)) for t in r.terms]
    masses = [[made.mass((t,), sorted(three)) for t in r.terms] for three in order]
    by_shared, by_own = set(asked_by(shared)), [set(asked_by(p)) for p in own]
    found = []
    for done in range(len(order) + 1):
        now = range(done)
        found.append([max(0, *(singles[k] - pairs[k] + sum(masses[i][k] for i in now if order[i] in asked) for asked in (by_shared, by_own[k]))) for k in range(len(r.terms))])
    return found


def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca35g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={'-fhpc' if counting else '-rtsopts'}", "Main.agda"], cwd=root / "ca35g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = forests.blocks_of.Program(root / "out" / "Main", root / "ca35g" / ".hpc")
    return made


def compared(program: Program) -> list[str]:
    every = program.path.parent / "all.tix"
    rng = random.Random(35)
    asked = [*small_requests(random.Random(34)), *crowded(random.Random(35)), *(apart(p, n) for p in (2, 3) for n in range(8))]
    seen = Counter[str]()
    plans, agendas, traces = (program.ask([r.text(engine) for r in asked], every) for engine in "pnt")
    budgets: list[tuple[str, str]] = []
    steps = 0
    needed: list[tuple[int, int]] = []
    for r, plan_text, agenda_text, trace_text in zip(asked, plans, agendas, traces, strict=True):
        made, want, shared, own = account(r, plan_text)
        order = agenda(r, agenda_text, shared, own)
        first = len(set(asked_by(shared)))
        rising = lows(r, made, order, shared, own)
        added = list(map(sum, rising))
        (sl, _), (ol, oh), (bl, _) = (map(int, want[e].split()) for e in "sob")
        text = " ".join(map(str, [first, len(order), oh, 1, *added]))
        if trace_text != text:
            fail(f"{r.text('t')}: the program prints {trace_text}; expected {text}")
        mass = int(want["e"])
        if not (added[-1] == bl and added[first] >= sl and added[-1] <= mass <= oh) or any(a > b for before, after in zip(rising, rising[1:]) for a, b in zip(before, after, strict=True)):
            fail(f"{r.text('t')}: the limits don't rise to CA34G's: {added}, {want}")
        steps += len(order)
        rest = len(order) - first
        for engine in "BL":
            g = rng.randrange(rest + 3)
            done = min(first + g, len(order))
            budgets.append((with_budget(r.text("x"), engine, g), f"{added[done]} {oh} {done} {len(order) - done}"))
        each = [forests.Account.limits(made, t, p)[0] for t, p in zip(r.terms, own, strict=True)]
        seen["the agenda has triples besides the shared forest's"] += rest > 0
        seen["  a triple is asked for by two forests or more"] += sum(len(set(asked_by(p))) for p in (shared, *own)) > len(order) > 0 and len(r.terms) > 1
        seen["  a term's own forest gives it a lower limit that is lower than the shared one's"] += any(a < b for a, b in zip(each, rising[first], strict=True))
        seen["    for the sum of all terms too"] += ol < sl
        seen["  the lower limit rises after the shared forest's triples"] += added[-1] > added[first]
        seen["    and reaches the mass of the union"] += added[-1] > added[first] and added[-1] == mass
        seen["  the shared forest's triples alone give more than CA34G's shared limit"] += added[first] > sl
        if added[-1] > added[first]:
            needed.append((next(g for g in range(rest + 1) if added[first + g] == added[-1]), rest))
    # A budget far above the need is not counted down: this one would take hours.
    for engine in "BL":
        budgets.append((with_budget(r.text("x"), engine, 10**12), f"{added[-1]} {oh} {len(order)} 0"))
    for (text, answer), got in zip(budgets, program.ask([t for t, _ in budgets], every), strict=True):
        if got != answer:
            fail(f"{text}: the program prints {got}; expected {answer}")
    whole = next(r for r in asked if len(r.terms) == 2 and r.positions).text("t")
    malformed = ["t", "B", "B 1", whole.rsplit(" ", 1)[0], f"{whole} 1", f"z{whole[1:]}", with_budget(whole, "B", 1) + " 1"]
    if refused := [(a, got) for a, got in zip(malformed, program.ask(malformed, every), strict=True) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(n for name, n in seen.items() if "alone give more" not in name):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} families of blocks with up to 4 terms: the agenda, both limits after each of {steps} triples, and two budgets for each family, one worked out step by step and one at the end; and a budget of 10^12 in both ways",
            *(f"  {name}: {n}" for name, n in seen.items()),
            f"where the lower limit rises after the shared forest's triples, the last rise needs {sum(a for a, _ in needed)} of the {sum(b for _, b in needed)} further triples",
            f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# CA34G's family of blocks in different terms, and equal blocks

def families() -> Iterator[tuple[str, Request, int]]:
    """With the number of times that the answers for fewer positions have to be doubled"""
    same = forests.blocks_of.same(10)
    yield "10 blocks with the same 256 tuples, 16 terms", forests.request(same.blocks, same.forest, 8, forests.sums.terms_of(8, 16)), 0
    for size in (10, 20, 30):
        for positions in (4, 8, 32):
            yield f"{size} blocks in different terms, {positions} positions", apart(positions, size), positions - 4


WAYS: Final = ("c", "b", "0", "B 0", "B half", "B all", "L all")
EXPLAINED: Final = ("Ways: c the lower limit of the shared forest and the upper one of the separate forests, by CA34G's table; b CA34G's better limit in each term, all triples at once by the table; 0 the new way before any triple; "
                    "B 0, half and all: the shared forest's triples, and then none, half and all of the others, each step worked out; L all: the same as B all, worked out at the end")


def loads(program: Program) -> list[tuple[str, str, str, str]]:
    """Family, way, request and answer. The terms of `apart` don't look at the further positions, so each of them doubles every mass."""
    every = program.path.parent / "loads.tix"
    found = []
    for name, r, doubled in families():
        base = apart(4, len(r.blocks)) if doubled else r
        made, want, shared, own = account(base, program.ask([base.text("p")], every)[0])
        order = agenda(base, program.ask([base.text("n")], every)[0], shared, own)
        added = [sum(x) << doubled for x in lows(base, made, order, shared, own)]
        top = int(want["v"]) << doubled
        first, rest = len(set(asked_by(shared))), len(order) - len(set(asked_by(shared)))
        text = r.text("x")
        for way in WAYS:
            if way in "cb":
                found.append((name, way, r.text(way), " ".join(str(int(n) << doubled) for n in want[way].split())))
            elif way == "0":
                found.append((name, way, r.text("0"), f"{added[0]} {top} 0 {len(order)}"))
            else:
                g = {"0": 0, "half": rest // 2, "all": rest}[way[2:]]
                found.append((name, way, with_budget(text, way[0], g), f"{added[first + g]} {top} {first + g} {rest - g}"))
    return found


def curves(program: Program) -> list[str]:
    every = program.path.parent / "curves.tix"
    lines = ["the lower limit of `different terms`, 4 positions, after the shared forest's triples and then after so many more, and the upper limit. Only where it rises:"]
    for size in (10, 20, 30):
        first, whole, top, certified, *rising = map(int, program.ask([apart(4, size).text("t")], every)[0].split())
        after = rising[first:]
        lines.append(f"{size} blocks: {first} triples, {whole - first} more; " + ", ".join(f"{g}: {low}" for g, low in enumerate(after) if g == 0 or low > after[g - 1]) + f"; upper limit {top}, certified {certified}")
    return lines


COUNTED: Final = (("CA34G.Forests", "masses"), ("CA13H.Store", "tell"), ("CA34G.Forests", "pair'45'at"), ("CA34G.Forests", "triple'45'at"), ("CA30E.Grow", "insert"), ("CA35G.Refining", "at'45'three"), ("CA35G.Refining", "at'45'two"), ("CA35G.Refining", "at'45'one"), ("CA35G.Refining", "add'45'to"))


def counted(program: Program, every: list[tuple[str, str, str, str]]) -> list[str]:
    lines = ["what one request enters: blocks and joint blocks solved (CA34G.Forests.masses), conditions told to the store (CA13H.Store.tell), readings of the table for two and for three members with their steps (pair-at, triple-at),",
             "steps to put an edge in its place (CA30E.Grow.insert), steps to a place in the table of the agenda (CA35G.Refining.at-three, at-two, at-one), and rows that a triple is added to (add-to)", EXPLAINED,
             "family; way | answer | masses | tell | pair-at | triple-at | insert | at-three | at-two | at-one | add-to"]
    for name, way, text, want in every:
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{name}, {way}: {answer}; expected {want}")
        lines.append(f"{name}; {way} | {answer} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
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
    lines = [f"milliseconds for one request in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; no run took longer than 600 s; bytes allocated; and the most live data, from a further run with a complete collection after each 64 kB (+RTS -A64k -G1).", EXPLAINED, "family; way | time | allocated | live"]
    for name, way, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (name, way)]

        def measured(*options: str) -> dict[str, str]:
            done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", *options, "-RTS"], input=text, capture_output=True, text=True, check=True)
            return dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))

        lines.append(f"{name}; {way} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {measured()['bytes allocated']} | {measured('-A64k', '-G1')['max_bytes_used']}")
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
