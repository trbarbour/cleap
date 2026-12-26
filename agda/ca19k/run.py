#!/usr/bin/env python3
"""Step CA19K: a compiled client of CA18F's search that can pause, its replies compared with an account that shares no code
with it, its repeated work counted, and each request timed by itself (doc/reports/REPORT-CA19K.md). Run by hand; the study's
check covers agda/clients/CA19K and agda/test/refused/CA19K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca19k/run.py check'                 replies, pauses, translated quotas, calls; against ca20g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19k/run.py record'                the same, but write agda/ca20g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19k/run.py fault'                 five wrong clients; the check must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19k/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19k/run.py memory'                live and resident memory, not timed
    python3 agda/ca19k/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
counting is GHC's (`-fhpc`), in a program of its own built with -O0. The times are taken in the process that searches
(ca19k/Timed.agda), in a program with Agda's usual flags. A checksum of all replies is compared in every timed run.
"""
import csv
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca20g" / "recorded.txt"         # since the repair; ca19k/recorded.txt has the counts before it
ALL: Final = 10 ** 9
Plan = tuple[tuple[int, int, int], ...]                  # answers, quota, how often


def fail(message: str) -> NoReturn:
    sys.exit(f"ca19k: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
older: Final = landed("ca17d")                           # the keys, and a second account for small trees
timing: Final = older.f                                  # how a program is run: CA10F's
peaks: Final = older.b                                   # how its memory is read: CA13B's


# ---------------------------------------------------------------------------------------------------------------------
# The account. It walks the tree path by path, and makes a list of all microsteps. It knows nothing of stores.

@dataclass(frozen=True)
class Work:
    member: str                                          # a, b or d: CA17D's brooms
    p: int
    m: int
    h: int
    n: int                                               # the first limit; each later one is higher by one

    def text(self, engine: str, demand: str, plan: Plan) -> str:
        return " ".join(map(str, (engine + self.member + demand, self.p, self.m, self.h, self.n, *(x for group in plan for x in group))))


@dataclass(frozen=True)
class Step:
    answer: int | None
    phase: str                                           # after it
    older: int                                           # the transition of CA17D's search that it belongs to, from 0
    waiting: int                                         # how many choices wait untouched after it


Node = tuple[int, int, bool] | None                      # choices decided, the path's number, the first side; None fails


def sides(w: Work, node: Node) -> tuple[Node, Node]:
    assert node is not None and node[0] < w.p
    d, v, first = node
    if d < w.m:                                          # the stem: every right side fails
        return (d + 1, v, first), None
    return (d + 1, 2 * v, first), (d + 1, 2 * v + 1, first or d == 0)


@cache
def steps(w: Work) -> tuple[Step, ...]:
    found: list[Step] = []
    transition = 0
    now: list[tuple[Node, int]] = [((0, 0, False), w.n)]                     # the last one is the leftmost
    later: list[Node] = []
    while True:
        while now:
            node, fuel = now.pop()
            answer = None
            if node is None:
                pass
            elif node[0] == w.p + 1 or w.p == 0:
                answer = 2 * node[1] + node[2]
            elif node[0] == w.p:                         # the first choice is read again
                now.append(((w.p + 1, node[1], node[2]), fuel))
            elif fuel == 0:
                later.append(node)
            else:
                now += [(side, fuel - 1) for side in reversed(sides(w, node))]
            found.append(Step(answer, "running" if now else "cut" if later else "exhausted", transition, len(later)))
            transition += 1
        if not later:
            return tuple(found)
        found += [Step(None, "preparing", transition, j) for j in reversed(range(len(later)))] + [Step(None, "running", transition, 0)]
        transition += 1
        now = [(side, 0) for node in reversed(later) for side in reversed(sides(w, node))]
        later = []


@dataclass(frozen=True)
class Reply:
    answers: tuple[int, ...]
    phase: str
    spent: int                                           # microsteps

    def whole(self) -> str:
        return "".join(f"{v} " for v in self.answers) + self.phase + "\n"

    def summary(self) -> str:
        return f"{len(self.answers)} {sum(self.answers)} {self.phase}\n"

    def shown(self, demand: str) -> str:
        return self.whole() if demand == "r" else self.summary()


def replies(w: Work, plan: Plan, atomic: bool = False) -> Iterator[Reply]:
    """With `atomic`, each quota is one of CA17D's transitions."""
    all_steps, at, phase = steps(w), 0, "running"
    for k, q, times in plan:
        for _ in range(times):
            answers, start = [], at
            last = (all_steps[at].older if at < len(all_steps) else 0) + q
            while at < len(all_steps) and len(answers) < k and (all_steps[at].older < last if atomic else at - start < q):
                if (answer := all_steps[at].answer) is not None:
                    answers.append(answer)
                phase = all_steps[at].phase
                at += 1
            yield Reply(tuple(answers), phase, at - start)


def until_end(w: Work, k: int, q: int, before: Plan = (), atomic: bool = False) -> Plan:
    """After `before`, requests of one kind up to and with the one that comes to the end."""
    length = len(steps(w))
    at = sum(r.spent for r in replies(w, before, atomic))
    for times, reply in enumerate(replies(w, (*before, (k, q, length)), atomic), 1 - sum(t for _, _, t in before)):
        at += reply.spent if times > 0 else 0
        if times > 0 and at == length:
            return (*before, (k, q, times))
    fail(f"{w} has no end")


def translated(w: Work, plan: Plan) -> Plan:
    """The same requests, each with exactly the microsteps of its older transitions, however many answers it wants."""
    all_steps, at, found = steps(w), 0, list[tuple[int, int, int]]()
    sizes = Counter(s.older for s in all_steps)
    for (k, q, _), reply in zip([(k, q, 1) for k, q, times in plan for _ in range(times)], replies(w, plan, atomic=True), strict=True):
        first = all_steps[at].older if at < len(all_steps) else 0
        quota = sum(sizes[t] for t in range(first, min(first + q, all_steps[-1].older + 1))) if at < len(all_steps) else 0
        found.append((k, quota, 1))
        at += reply.spent
    return joined(found)


def joined(groups: Iterable[tuple[int, int, int]]) -> Plan:
    found: list[tuple[int, int, int]] = []
    for k, q, times in groups:
        if found and found[-1][:2] == (k, q):
            found[-1] = (k, q, found[-1][2] + times)
        else:
            found.append((k, q, times))
    return tuple(found)


def walked_twice(w: Work) -> None:
    """CA17D's account walks another representation of the tree, and has the stores."""
    mine = steps(w)
    theirs = older.walk(older.Work(w.member, w.p, w.m, w.h, w.n))
    last = {s.older: s for s in mine}
    if [(s.answer, s.phase) for _, s in sorted(last.items())] != [
            (a.answer[0] if a.answer else None, "running" if a.pending else "cut" if a.waiting else "exhausted") for a in theirs]:
        fail(f"the two accounts differ on {w}")


# ---------------------------------------------------------------------------------------------------------------------
# The two programs

@dataclass(frozen=True)
class Programs:
    root: Path

    @property
    def counting(self) -> Path:
        return self.root / "counting" / "Main"

    @property
    def timed(self) -> Path:
        return self.root / "timed" / "Timed"

    def build(self, *which: str) -> "Programs":
        def one(name: str) -> str | None:
            flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc", "Main.agda"), "timed": ("--ghc-flag=-rtsopts", "Timed.agda")}[name]
            copy = self.root / f"for-{name}"             # Agda's interfaces aren't shared by two processes
            for part in ("src", "clients", "ca19k"):
                shutil.copytree(self.root / part, copy / part, dirs_exist_ok=True)
            done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags], cwd=copy / "ca19k", capture_output=True, text=True)
            return None if done.returncode == 0 else f"{name} is not compiled: {done.stdout[-3000:]}{done.stderr}"
        with ThreadPoolExecutor(2) as pool:
            if bad := [message for message in pool.map(one, which) if message]:
                fail("\n".join(bad))
        return self

    def ask(self, requests: list[str], counts: str) -> list[str]:
        """All lines that the program prints."""
        tix = self.root / f"{counts}.tix"
        tix.unlink(missing_ok=True)
        done = subprocess.run([str(self.counting)], input="".join(r + "\n" for r in requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "HPCTIXFILE": str(tix)}, cwd=self.root)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        return done.stdout.splitlines(keepends=True)

    def entered(self, counts: str, module: str, function: str) -> int:
        """How often that function was entered, read as in step CA19H."""
        name = f"MAlonzo.Code.{module}"
        mixes, text = self.root / "for-counting" / "ca19k" / ".hpc", (self.root / f"{counts}.tix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (mixes / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', text)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["du_{function}_\d+"\]', box)]
        if not wanted:
            fail(f"{module} has no function {function}")
        return sum(wanted)                               # CA14G has two searches with an `advance`; one runs here


# ---------------------------------------------------------------------------------------------------------------------
# Comparing. `l`, `c`, `s` and `t` get the same quotas. `o` gets older quotas, and is compared with `c` and `s` at translated ones only.

BY_HAND: Final = {
    # Two paths. The key is decided, read again, and then the answer is there. In the first round it only waits.
    "ar 1 0 0 0 9 1 1 9 1 1 9 1 1 9 9 1": {"lcts": "cut\npreparing\nrunning\n0 3 exhausted\n", "o": "cut\nrunning\nrunning\n0 3 exhausted\n"},
    "av 1 0 0 0 1 99 3": {"lctso": "1 0 running\n1 3 exhausted\n0 0 exhausted\n"},
    "ar 0 0 0 0 0 5 1 5 0 1 1 1 1": {"lctso": "running\nrunning\n0 exhausted\n"},
    "xv 1 0 0 0 1 1 1": {"lctso": "not a request\n"}, "ax 1 0 0 0 1 1 1": {"lctso": "not a request\n"},
    "av 1 0 0 0 1 1": {"lctso": "not a request\n"}, "av 1 0 0": {"lctso": "not a request\n"}}


def small() -> list[Work]:
    sizes = [("a", 0, 0, 0)] + [(e, p, m, 0) for e in "ab" for p in range(1, 5) for m in range(p + 1)] + [("d", p, m, h) for p in range(1, 4) for m in range(p + 1) for h in (0, 3)]
    return [Work(*size, n) for size in sizes for n in range(3)]


def wrong(programs: Programs) -> tuple[list[str], list[str]]:
    """What is reported of the comparison, and the requests that aren't answered as expected."""
    asked: list[tuple[str, str]] = [(e + request, text) for request, wants in BY_HAND.items() for engines, text in wants.items() for e in engines]
    seen = Counter[str]()
    for w in small():
        walked_twice(w)
        size = len(steps(w))
        plans: list[Plan] = [((1, 1, size + 1),), ((ALL, 1, size + 1),), ((2, 3, size // 2 + 1),), ((1, ALL, 3), (ALL, ALL, 1)),
                             *(((ALL, j, 1), (ALL, ALL, 2)) for j in range(size + 1))]
        for plan in plans:
            got = list(replies(w, plan))
            seen.update(r.phase for r in got)
            for demand in "rv":
                asked += [(w.text(e, demand, plan), "".join(r.shown(demand) for r in got)) for e in "lcts"]
            old = list(replies(w, plan, atomic=True))
            asked += [(w.text("o", "r", plan), "".join(r.whole() for r in old)), *((w.text(e, "r", translated(w, plan)), "".join(r.whole() for r in old)) for e in "cs")]
    for phase in ("running", "preparing", "cut", "exhausted"):
        if not seen[phase]:
            fail(f"no reply is {phase}")
    bad: list[str] = []
    parts = [asked[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.ask([r for r, _ in parts[j]], f"compare{j}"), range(4)), strict=True):
            for request, want in part:
                lines, got = got[:want.count("\n")], got[want.count("\n"):]
                if "".join(lines) != want:
                    bad.append(f"'{request}' prints {''.join(lines)[:200]!r}; expected {want[:200]!r}")
    return [f"compared: {len(small())} trees with their first limits, {len(asked)} sessions; the last replies are {', '.join(f'{phase} {seen[phase]}' for phase in sorted(seen))}"], bad


def spending(programs: Programs) -> list[str]:
    """One request with an older quota of r, at every place where the older search can pause: with its translated quota,
    and with twice r and one for each choice that waits, which CA18F proves to be enough."""
    kinds, asked, wants = Counter[str](), list[str](), list[str]()
    for w in small():
        all_steps = steps(w)
        sizes = Counter(s.older for s in all_steps)
        begin = 0
        for t in range(max(sizes) + 1):
            waiting = all_steps[begin - 1].waiting if begin else 0
            for r in range(1, 6):
                exact = sum(sizes[u] for u in range(t, t + r))
                bound = 2 * r + waiting
                if exact > bound:
                    fail(f"{w} at {t}: {r} transitions are {exact} microsteps, above the bound {bound}")
                for k in (1, 2, ALL):
                    prefix = ((ALL, begin, 1),) if begin else ()
                    exactly, large = (list(replies(w, (*prefix, (k, q, 1))))[-1] for q in (exact, bound))
                    settled = len(exactly.answers) == k or exactly.phase == "exhausted"
                    same = exactly.whole() == large.whole()
                    if settled and not same:
                        fail(f"{w} at {t}, {r}, {k}: a settled request is changed")
                    kinds["nothing more is wanted, or the end: the same" if settled else "something is wanted, and still the same" if same
                          else "something is wanted, and the phase alone is changed" if exactly.answers == large.answers else "something is wanted, and there are more answers"] += 1
                    for q in (exact, bound):
                        asked.append(w.text("s", "r", (*prefix, (k, q, 1))))
                        wants.append("".join(reply.whole() for reply in replies(w, (*prefix, (k, q, 1)))))
            begin += sizes[t]
    got = "".join(programs.ask(asked, "spending"))
    if got != "".join(wants):
        fail("a request with a bound or a translated quota isn't answered as the account says")
    return [f"translated quotas against their bound, {len(asked) // 2} requests, all run in both ways:", *(f"  {kind}: {amount}" for kind, amount in sorted(kinds.items()))]


# ---------------------------------------------------------------------------------------------------------------------
# Counting. The control asks again for each of the three things that it needs of a request, though its replies are right.

ENGINES: Final = {"l": ("CA17B.Machine", "tick", "CA14G.Machine"), "c": ("CA18F.Machine", "tick", "CA17D.Machine"), "s": ("CA19K.Once", "tick'8321'", "CA17D.Machine"),
                  "o": (None, None, "CA17D.Machine"), "t": ("CA18F.Machine", "tick", "CA17D.Machine")}


def counted(programs: Programs) -> list[str]:
    lines = ["calls for one microstep, `tick`, and for one transition of a round, `advance`",
             "session | requests | tick: l, c and s | t | advance: o and s | c and l | t"]
    cases = [(w, k, q) for w, k, q in ((Work("a", 4, 0, 0, 0), ALL, 5), (Work("a", 26, 20, 0, 25), ALL, ALL), (Work("a", 26, 20, 0, 25), 3, 7),
                                       (Work("b", 26, 20, 0, 25), ALL, 10), (Work("d", 8, 0, 30, 3), 1, ALL))]
    for w, k, q in cases:
        plan = until_end(w, k, q)
        spent = [r.spent for r in replies(w, plan)]
        ticks, moves = dict[str, int](), dict[str, int]()
        for engine, (module, tick, inner) in ENGINES.items():
            mine = until_end(w, k, q, atomic=True) if engine == "o" else plan
            if "".join(programs.ask([w.text(engine, "v", mine)], "counted")) != "".join(r.summary() for r in replies(w, mine, engine == "o")):
                fail(f"{w}: {engine} isn't answered as the account says")
            if module and tick:
                ticks[engine] = programs.entered("counted", module, tick)
            moves[engine] = programs.entered("counted", inner, "advance")
        once = sum(amount == 1 for amount in Counter(s.older for s in steps(w)).values())
        # The control asks three times for each request but the last: what that one leaves is not asked for.
        if ticks != (want := {"l": sum(spent), "c": sum(spent), "s": sum(spent), "t": 3 * sum(spent) - spent[-1]}):
            fail(f"{w}, {k}, {q}: `tick` is called {ticks} times; expected {want}")
        # One for each transition, in all of them since step CA20G repaired CA17B and CA18F. Before it `c` and `l` had three.
        if {e: moves[e] for e in "oscl"} != (want := {"o": once, "s": once, "c": once, "l": once}) or moves["t"] <= once:
            fail(f"{w}, {k}, {q}: `advance` is called {moves} times; expected {want}, and more by the control")
        lines.append(f"{w.member} {w.p} {w.m} {w.h} {w.n}, {k if k < ALL else 'all'} within {q if q < ALL else 'any'} | {len(spent)} | {sum(spent)} | {ticks['t']} | {once} | {once} | {moves['t']}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring. The first request brings the search to the end of a round, where `wide` choices wait at once. What follows is
# the transfer, one microstep for each and one more, and the last round, which has four transitions for each.

def frontier(member: str, bits: int, m: int, h: int = 0) -> Work:
    return Work(member, m + bits + 1, m, h, m + bits)


MAIN: Final = (frontier("a", 13, 100), frontier("b", 13, 100), frontier("d", 13, 100, 200))
GROWN: Final = tuple(frontier("a", bits, 100) for bits in (11, 12, 14, 15))
VARIANTS: Final = {
    "o, one request": ("o", ALL), "s, one request": ("s", ALL), "c, one request": ("c", ALL), "l, one request": ("l", ALL),
    "o, 100 each": ("o", 100), "s, the same replies": ("translated", 100), "s, 100 each": ("s", 100), "c, 100 each": ("c", 100), "l, 100 each": ("l", 100),
    "s, 1000 each": ("s", 1000), "s, 10 each": ("s", 10), "s, pauses": ("s", 0), "c, pauses": ("c", 0)}
FEW: Final = ("o, 100 each", "s, the same replies", "s, 100 each", "c, 100 each")
RUNS: Final = [(w, v) for w in MAIN for v in VARIANTS] + [(w, v) for w in GROWN for v in FEW]


@dataclass(frozen=True)
class Case:
    request: str
    requests: int
    checksum: int


@cache
def case(w: Work, variant: str) -> Case:
    engine, q = VARIANTS[variant]
    before = next(j for j, s in enumerate(steps(w), 1) if s.phase == "cut")
    wide = steps(w)[before - 1].waiting
    if wide != 2 ** (w.p - w.m - 1) or steps(w)[before - 1].older != before - 1:
        fail(f"{w} isn't a first round that leaves one wide frontier")
    first = ((ALL, before, 1),)
    if q == 0:
        plan: Plan = (*first, (ALL, wide // 2, 1), (ALL, wide - wide // 2, 1), (ALL, 1, 1), (ALL, ALL, 1))
        got = list(replies(w, plan))
        if [r.phase for r in got] != ["cut", "preparing", "preparing", "running", "exhausted"]:
            fail(f"{w}: the pauses aren't before, within and after the transfer")
    elif engine in "ol":
        plan = until_end(w, ALL, q, first, atomic=engine == "o")
        got = list(replies(w, plan, atomic=engine == "o"))
    elif engine == "translated":
        old = until_end(w, ALL, q, first, atomic=True)
        plan = translated(w, old)
        got = list(replies(w, plan))
        if [r.summary() for r in got] != [r.summary() for r in replies(w, old, atomic=True)]:
            fail(f"{w}: the translated quotas don't give the older replies")
    else:
        plan = until_end(w, ALL, q, first)
        got = list(replies(w, plan))
    checksum = 7
    for c in "".join(r.summary() for r in got):
        checksum = (31 * checksum + ord(c)) % 1000000007
    return Case(w.text("s" if engine == "translated" else engine, "v", plan), len(got), checksum)


@dataclass(frozen=True)
class Timed:
    each: tuple[tuple[int, int], ...]                    # nanoseconds: elapsed, and of these in collections
    sample: "timing.Sample"


def timed(programs: Programs, w: Work, variant: str, options: tuple[str, ...] = ()) -> Timed:
    this = case(w, variant)
    sample = timing.run(programs.timed, this.request, options)
    if sample is None:
        fail(f"'{this.request[:80]}' was stopped")
    *notes, last = sample.output.splitlines()
    if last != f"sum {this.checksum}" or len(notes) != this.requests:
        fail(f"'{this.request[:80]}' has {len(notes)} replies and {last}; expected {this.requests} and {this.checksum}")
    return Timed(tuple((int(a), int(b)) for a, b in map(str.split, notes)), sample)


def name(w: Work) -> str:
    return f"{w.member} {w.p} {w.m} {w.h}"


LONGEST: Final = 5


def measure(programs: Programs, rounds: int, raw: Path) -> None:
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {timing.TIME_LIMIT:.0f} s, heap {timing.MEMORY_LIMIT}; "
          f"one warm-up, then {rounds} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    for w, variant in RUNS:
        case(w, variant)
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "tree", "variant", "requests", "first us", "others us", "longest us", "longest without collections us", "the five longest, number:us:collections us", "process s", "allocated MB"])
        for turn in range(rounds + 1):                   # the first round is a warm-up
            for w, variant in RUNS if turn % 2 else reversed(RUNS):
                got = timed(programs, w, variant)
                if not turn:
                    continue
                (first, _), *others = got.each
                longest = sorted(range(len(others)), key=lambda j: -others[j][0])[:LONGEST] if "pauses" not in variant else range(len(others))
                table.writerow([turn, name(w), variant, len(got.each), first // 1000, sum(t for t, _ in others) // 1000, f"{max(t for t, _ in others) / 1000:.1f}",
                                f"{max(t - c for t, c in others) / 1000:.1f}", " ".join(f"{j + 1}:{others[j][0] / 1000:.1f}:{others[j][1] / 1000:.1f}" for j in longest),
                                f"{got.sample.elapsed:.4f}", f"{got.sample.allocated:.1f}"])
    print(f"measured: {len(RUNS)} sessions, {rounds} times each, every checksum compared; none stopped or skipped")
    table_of(raw)


def spread(values: list[float]) -> str:
    digits = 1 if statistics.median(values) >= 10 else 2
    return f"{statistics.median(values):.{digits}f} ({min(values):.{digits}f}-{max(values):.{digits}f})"


def table_of(raw: Path) -> None:
    """The tables, from the raw samples alone. The first request, which only prepares, is not in them."""
    groups: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault((row["tree"], row["variant"]), []).append(row)
    print("tree | requests | how many | longest request, ms, median (range) | the same without collections | all requests, ms | allocated MB")
    for w, variant in RUNS:
        rows = groups[name(w), variant]
        ms = [spread([float(row[column]) / 1000 for row in rows]) for column in ("longest us", "longest without collections us", "others us")]
        print(f"{name(w)} | {variant} | {int(rows[0]['requests']) - 1} | {' | '.join(ms)} | {statistics.median(float(row['allocated MB']) for row in rows):.0f}")
    print("search | tree | first half of the transfer, ms | second half | its last microstep | the last round")
    for variant in ("s, pauses", "c, pauses"):
        for w in MAIN:
            each = [[float(part.split(":")[1]) / 1000 for part in row["the five longest, number:us:collections us"].split()] for row in groups[name(w), variant]]
            print(f"{variant[0]} | {name(w)} | {' | '.join(spread(list(column)) for column in zip(*each, strict=True))}")


def memory(programs: Programs) -> None:
    print("tree | requests | live MB, the most that a collection found, with one for every megabyte | held from the system MB, default flags")
    for w, variant in [(w, v) for w in MAIN for v in VARIANTS if v not in ("s, 10 each", "s, 1000 each", "s, pauses", "c, pauses")]:
        usual, often = timed(programs, w, variant), timed(programs, w, variant, ("-G1", "-A1m", "-F0.1"))
        print(f"{name(w)} | {variant} | {often.sample.live:.1f} | {usual.sample.held:.0f}", flush=True)


# ---------------------------------------------------------------------------------------------------------------------

FAULTS: Final = (("the next request begins where this one began", "Client", "∷ once qs (taken s)", "∷ once qs s"),
                 ("a summary forgets the first answer", "Client", "counted vs p 0 0", "counted (skip vs) p 0 0\n  where\n  skip : List Nat → List Nat\n  skip []       = []\n  skip (_ ∷ us) = us"),
                 ("a pause in the transfer is shown as running", "Program", 'showPhase preparing        = "preparing"', 'showPhase preparing        = "running"'),
                 ("the repair is undone", "Once", "settle (C.advance vs ws n t x k)", "lift (C.advance vs ws n t x k)"),
                 ("the older search is asked for one transition more", "Program", "asked = C.ask unit ;", "asked = λ k q → C.ask unit k (suc q) ;"))


def fault(programs: Programs) -> None:
    for what, module, old, new in FAULTS:
        file = programs.root / "clients" / "CA19K" / f"{module}.agda"
        text = file.read_text()
        if text.count(old) != 1:
            fail(f"the fault was not put in: {what}")
        file.write_text(text.replace(old, new))
        _, bad = wrong(programs.build("counting"))
        if not bad:                                      # right results: the counts have to notice it
            try:
                counted(programs)
            except SystemExit as stop:
                bad = [str(stop)]
        file.write_text(text)
        if not bad:
            fail(f"not noticed: {what}")
        print(f"{what}: noticed, {len(bad)} times; {bad[0]}", flush=True)


def main() -> None:
    rounds, raw, command = 0, Path(), ""
    match sys.argv[1:]:
        case ["check" | "record" | "memory" | "fault" as command]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure" as command, number, file] if number.isdigit() and int(number) >= 7:
            rounds, raw = int(number), Path(file).resolve()
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as directory:
        programs = Programs(Path(directory))
        for part in ("src", "clients", "ca19k"):
            shutil.copytree(HERE / part, programs.root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        match command:
            case "fault":
                fault(programs)
            case "measure":
                measure(programs.build("timed"), rounds, raw)
            case "memory":
                memory(programs.build("timed"))
            case _:
                said, bad = wrong(programs.build("counting"))
                if bad:
                    fail("\n".join(bad[:5]))
                report = "\n".join([*said, *spending(programs), *counted(programs)]) + "\n"
                print(report, end="")
                if command == "record":
                    RECORDED.write_text(report)
                elif report != RECORDED.read_text():
                    fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
