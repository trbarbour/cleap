#!/usr/bin/env python3
"""Step I35: the round after PR 473 replayed with batches, under several rules for who may share one.

Reads round-3.18.json beside it (take_round.py wrote it) and the commits of a full clone. No network. Prints Markdown.

    scripts/i35/replay.py              the tables of doc/reports/REPORT-I35.md, about a minute
    scripts/i35/replay.py why          for each pair of changes that could have met, why it may not share a batch

What is recorded: when each change was ready and could be chosen, how long its own run took, and what the queue spent
around it. What is modelled: which changes form a batch, and how long a batch's run takes (`Cost`). The planner is the
one of batch.py, driven by the clock of model.py. Changes without a suite (documents) land beside the queue and are left out.
"""
from __future__ import annotations

import functools
import itertools
import json
import random
import statistics
import sys
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from datetime import datetime
from multiprocessing import get_context
from pathlib import Path
from typing import Any, Final, Literal

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "i27"), str(HERE.parent)]
import batch            # noqa: E402
import change_routes    # noqa: E402
import integrate        # noqa: E402
import pair             # noqa: E402
from batch import Candidate, Entry, Params   # noqa: E402
from model import Host, drive, judge         # noqa: E402

ROOT: Final = str(HERE.parents[1])
SHARED_JOBS: Final = frozenset({"changes", "scripts", "all green"})      # a run has them once, whatever else it does
LOOK: Final = 45.0                                                       # seconds from a landing to the next choice
WORKERS: Final = 4

# Lists that many changes add a line to. The first three are written by a program (`lake exe inventory`).
GENERATED: Final = frozenset({"Audit/InventoryExamples.lean", "Cleap/Bridge/AuditAllImports.lean", "Cleap/Bridge/E5Fixtures.lean"})
REGISTERS: Final = frozenset({"CleapTests.lean", "Cleap/Bridge/E3CompanyV5.lean", "Cleap/Bridge/E3CompanyV7.lean",
                              "Cleap/Bridge/E9Tests.lean"})
AUDIT_LISTS: Final = frozenset({"Audit/Library.lean", "Audit/Registration.lean"})


@dataclass(frozen=True)
class Item:
    pr: int
    title: str
    suites: change_routes.Suites
    head: str
    merge: str
    files: frozenset[str]
    ready: float                     # seconds from the origin; the latest readiness
    word: float                      # ... and no longer held back by the integrator for a reason of its own
    needs: frozenset[int]            # changes that it was built on
    lag: float                       # from the landing of the last of these to when it could be chosen
    landed: float
    around: float                    # what the queue spent before and after its run
    run: float
    lean: float                      # runner minutes by suite, and of the jobs that every run has
    agda: float
    common: float


def at(s: str) -> datetime:
    return datetime.fromisoformat(s)


@functools.cache
def load() -> tuple[datetime, tuple[Item, ...], tuple[int, ...]]:
    """The changes that needed a suite, in landing order, and the numbers of those whose record is too thin to replay."""
    data = json.loads((HERE / "round-3.18.json").read_text())
    origin = at(data["landings"][0]["opened"])
    code = [l for l in data["landings"] if not change_routes.suites(integrate.tree_diff(f"{l['merge']}^1", l["merge"], cwd=ROOT)).none]
    when = {l["pr"]: (at(l["merged"]) - origin).total_seconds() for l in code}
    out: list[Item] = []
    unknown: list[int] = []
    previous = 0.0
    for l in code:
        if l["run"] is None or not any(e["event"] == "Ready" for e in l["events"]):
            unknown.append(l["pr"])
        else:
            out.append(item(l, origin, previous, when))
        previous = when[l["pr"]]
    return origin, tuple(out), tuple(unknown)


def item(l: dict[str, Any], origin: datetime, previous: float, when: dict[int, float]) -> Item:
    def s(t: str) -> float:
        return (at(t) - origin).total_seconds()
    events, landed = l["events"], s(l["merged"])
    ready = [e for e in events if e["event"] == "Ready"]
    needs = frozenset(int(e["on"]) for e in events if e["event"] == "Planned" and when.get(int(e["on"]), landed) < landed)
    word = s(ready[-1]["at"])
    freed = word
    for k, e in enumerate(events):
        if e["event"] == "Blocked":
            end = next((s(x["at"]) for x in events[k + 1:] if x["event"] in ("Blocked", "Unblocked")), None)
            assert end is not None, f"#{l['pr']} landed while blocked"
            freed = max(freed, end)
            if not e["by"].startswith("PR "):
                word = max(word, end)
    jobs = [j for j in l["run"]["jobs"] if j["conclusion"] != "skipped"]
    minutes = {j["name"]: (at(j["completed_at"]) - at(j["started_at"])).total_seconds() / 60 for j in jobs}
    start, green = s(l["run"]["created"]), max(s(j["completed_at"]) for j in jobs)
    begun = max(freed, previous)
    direct = start < freed              # it landed on the run that made it ready
    files = integrate.tree_diff(f"{l['merge']}^1", l["merge"], cwd=ROOT)
    agda = sum(v for k, v in minutes.items() if k.startswith("agda"))
    common = sum(v for k, v in minutes.items() if k in SHARED_JOBS)
    return Item(l["pr"], l["title"], change_routes.suites(files), ready[-1]["head"], l["merge"], files, s(ready[-1]["at"]), word, needs,
                max(0.0, freed - max((when[n] for n in needs), default=freed)), landed,
                max(0.0, (landed - begun) - (0 if direct else green - start)), 0 if direct else green - start,
                sum(minutes.values()) - agda - common, agda, common)


# ---------------------------------------------------------------------------------------------------------------
# Who may share a batch.

@dataclass(frozen=True)
class Rules:
    name: str
    size: int = 8
    wait: float = 300.0
    classes: pair.Rules | None = pair.PROPOSED   # which classes of paths are tested alone; None: none
    common: frozenset[str] = frozenset()         # paths that two members may both touch, if git merges them or a program writes them
    audit: frozenset[str] = frozenset()          # audit files that a member may change
    streams: Literal["any", "lean", "agda", "same"] = "any"      # who may share: anybody, Lean changes only, Agda changes only, or like with like
    stacks: bool = False                         # a change may stand behind the one it was built on, in one batch


SERIAL: Final = Rules("one at a time", size=1, wait=0)
I8: Final = Rules("I8 as written: two Lean changes", size=2, wait=0, classes=pair.TODAY, streams="lean")
APART: Final = Rules("no common file")
AGDA_ONLY: Final = replace(APART, name="no common file, Agda changes only", streams="agda")
SAME: Final = replace(APART, name="no common file, Lean with Lean and Agda with Agda", streams="same")
LISTS: Final = Rules("... but for the shared lists", common=GENERATED | REGISTERS)
STACKS: Final = replace(LISTS, name="... and stacks in one batch", stacks=True)
AUDIT: Final = replace(STACKS, name="... and entries in the audit's lists", common=GENERATED | REGISTERS | AUDIT_LISTS, audit=AUDIT_LISTS)
BOUND: Final = Rules("bound: whatever git merges", classes=None, common=GENERATED, stacks=True, wait=0)
ALL: Final = (SERIAL, I8, AGDA_ONLY, SAME, APART, LISTS, STACKS, AUDIT, BOUND)


@functools.cache
def tip() -> str:
    return load()[1][-1].merge


@functools.cache
def rebuilds(merge: str) -> frozenset[str]:
    """The modules that Lake rebuilds for a change, on the graph after the whole round, where every change is in."""
    files = next(i.files for i in load()[1] if i.merge == merge)
    return integrate.rebuild_set(tip(), files)


@functools.cache
def alone(i: Item, rules: Rules) -> str | None:
    if rules.classes is None:
        return None
    own = pair.own_directories(f"{i.merge}^1", i.merge, i.files, cwd=ROOT)
    kinds = sorted({w for p in i.files - rules.audit if (w := pair.excluded(p, own, rules.classes)) is not None})
    if kinds:
        return " and ".join(kinds)
    if integrate.memo_touched(sorted(i.files), integrate.memo_paths()):
        return "the memo comparison's paths"
    near = {m for m in rebuilds(i.merge)}
    return f"near the root: {len(near)} modules" if len(near) >= integrate.NEAR_ROOT else None


@functools.cache
def conflicts(a: str, b: str) -> frozenset[str]:
    return integrate.text_merge([a, b], cwd=ROOT).conflicted


@functools.cache
def apart(a: Item, b: Item, rules: Rules) -> str | None:
    """Why two changes may not share a batch, a before b."""
    if rules.streams == "lean" and not (a.suites.lean and b.suites.lean):
        return "not two Lean changes"
    if rules.streams == "agda" and (a.suites.lean or b.suites.lean):
        return "not two Agda changes"
    if rules.streams == "same" and a.suites != b.suites:
        return "not of the same stream"
    built_on = a.pr in b.needs
    if built_on and rules.stacks:
        return None                               # b's head contains a's: its reviewed change starts after a
    if rules.classes is not None:
        if both := sorted((a.files & b.files) - rules.common):
            return f"both touch {both[0]}"
        for x, y in ((a, b), (b, a)):
            lists = {integrate.module_of(p) for p in rules.common}
            if hit := sorted((rebuilds(x.merge) & {integrate.module_of(p) for p in y.files}) - lists, key=str):
                return f"depends: {hit[0]}"
    if clash := sorted(conflicts(a.head, b.head) - GENERATED):
        return f"conflict in {clash[0]}"
    return None


# ---------------------------------------------------------------------------------------------------------------
# The clock.

@dataclass(frozen=True)
class Cost:
    """A batch's run: the longest of its members' own runs, and `share` of what each other member's took beyond the shortest
    run of its suite in the round (which is what a run costs when next to nothing is rebuilt). Around it: the most that the
    queue spent around any member's run, and `each` seconds for every member after the first."""
    share: float = 1.0
    each: float = 60.0

    def seconds(self, items: list[Item]) -> tuple[float, float]:
        run = 0.0
        for suite in ("lean", "agda"):
            of = [i for i in items if getattr(i.suites, suite)]
            if of:
                floor = FLOOR()[suite]
                longest = max(i.run for i in of)
                over = sum(max(0.0, i.run - floor) for i in of) - max(0.0, longest - floor)
                run = max(run, longest + self.share * over)
        return run, max(i.around for i in items) + self.each * (len(items) - 1)

    def runner(self, items: list[Item]) -> float:
        return max(i.common for i in items) + max(i.lean for i in items) + max(i.agda for i in items)


@functools.cache
def FLOOR() -> dict[str, float]:
    items = load()[1]
    return {s: min(i.run for i in items if getattr(i.suites, s) and i.run > 0) for s in ("lean", "agda")}


@dataclass
class Recorded(Host):
    """model.Host with the round's arrivals: an entry is there once its change could be chosen."""
    items: dict[int, Item] = field(default_factory=dict)
    stacks: bool = False

    first: dict[int, float] = field(default_factory=dict)       # when each change landed, up to move `counted`
    counted: int = 0

    def entries(self) -> dict[int, Entry]:
        for m in self.moves[self.counted:]:
            for n in self.trees[m.after] - self.first.keys():
                self.first[n] = m.at
        self.counted = len(self.moves)
        out: dict[int, Entry] = {}
        for e in self.arrivals:
            i = self.items[e.pr]
            if e.pr in self.first or i.word > self.now:
                continue
            if self.stacks or all(n in self.first and self.first[n] + i.lag <= self.now for n in i.needs):
                out[e.pr] = e
        return out


@dataclass(frozen=True)
class Result:
    landed: dict[int, float]
    batches: tuple[tuple[int, ...], ...]     # what each run was for
    busy: float                              # seconds that the runs and what is around them took
    runner: float


def replay(rules: Rules, cost: Cost = Cost(), red: frozenset[int] = frozenset(), clash: frozenset[frozenset[int]] = frozenset()) -> Result:
    """`red`: changes that fail on any newer `main`, and so go back to their owners; `clash`: pairs that fail together."""
    items = {i.pr: i for i in load()[1]}

    def joins(members: tuple[Entry, ...], e: Entry) -> str | None:
        return next((w for m in members if (w := apart(items[m.pr], items[e.pr], rules)) is not None), None)

    def minutes(c: Candidate) -> float:
        run, around = cost.seconds([items[n] for n in c.prs])
        return (run + around) / 60
    arrivals = tuple(Entry(i.pr, i.head, "clean", i.ready, i.needs, alone(i, rules)) for i in items.values())
    host = Recorded(lambda t: bool(t & red) or any(c <= t for c in clash), arrivals, minutes, items=items, stacks=rules.stacks)
    # A change that can be chosen later than it was ready has no event of its own in the host's clock: these are the times.
    host.runs.update({(f"alarm {k}", 0): t for k, t in enumerate(sorted({i.word for i in items.values()}))})
    lags = sorted({i.lag for i in items.values() if i.needs and i.lag})
    journal = drive_with_lags(host, Params(rules.size, rules.wait, 0), joins, lags)
    judge(host, journal)
    landed: dict[int, float] = {}
    for m in host.moves:
        for n in host.trees[m.after] - set(landed):
            landed[n] = m.at
    runs = [[items[n] for n in t] for t in host.tests]
    return Result(landed, tuple(host.tests), sum(sum(cost.seconds(t)) for t in runs), sum(map(cost.runner, runs)))


def drive_with_lags(host: Recorded, params: Params, joins: batch.Joins, lags: list[float]) -> Any:
    """As model.drive, with an alarm for each lag after each landing."""
    journal = None
    while True:
        known = len(host.moves)
        journal = drive(host, params, joins, journal)
        for k, m in enumerate(host.moves):
            for lag in lags:
                host.runs.setdefault((f"lag {k} {lag}", 0), m.at + lag)
        if len(host.moves) == known:
            return journal


# ---------------------------------------------------------------------------------------------------------------
# The figures.

def quantile(xs: list[float], q: float) -> float:
    ys = sorted(xs)
    return ys[max(0, -int(-q * len(ys) // 1) - 1)]


def figures(r: Result) -> str:
    items = load()[1]
    waits = [(r.landed[i.pr] - i.ready) / 60 for i in items if i.pr in r.landed]
    sizes = Counter(map(len, r.batches))
    return (f"{len(r.batches)} | {len(waits) / len(r.batches):.1f} | {', '.join(f'{k}×{v}' for k, v in sorted(sizes.items(), reverse=True))} | "
            f"{statistics.median(waits):.0f} / {quantile(waits, .95):.0f} / {max(waits):.0f} | {sum(w <= 45 for w in waits)} | "
            f"{len(waits) / (r.busy / 3600):.1f} | {r.runner / len(waits):.0f}")


HEAD: Final = ("| Rule | Runs | Changes for each | Batches (size×number) | Wait: median / 95% / longest | Within 45 | Landed per busy hour | Runner min each |\n"
               "|---|---:|---:|---|---|---:|---:|---:|")


def under_failures(x: tuple[float, int]) -> tuple[float, ...]:
    """One draw of the changes that fail: the median wait of the changes that landed both ways, and the runs, both ways."""
    p, seed = x
    items, rng = load()[1], random.Random(seed)
    red = frozenset(i.pr for i in items if rng.random() < p)
    pairs = [replay(r, red=red) for r in (SERIAL, AUDIT)]
    both = [i for i in items if all(i.pr in r.landed for r in pairs)]
    return tuple(x for r in pairs for x in (statistics.median((r.landed[i.pr] - i.ready) / 60 for i in both), float(len(r.batches))))


def report() -> None:
    origin, items, unknown = load()
    print(f"{len(items)} changes with a suite, from #{items[0].pr} to #{items[-1].pr}; left out for want of a record: {list(unknown) or 'none'}. "
          f"Lean {sum(i.suites.lean and not i.suites.agda for i in items)}, Agda {sum(i.suites.agda and not i.suites.lean for i in items)}, "
          f"both {sum(i.suites.agda and i.suites.lean for i in items)}.\n")
    with ThreadPoolExecutor(WORKERS) as pool:            # fill the caches: each is a git merge
        list(pool.map(lambda i: rebuilds(i.merge), items))
        list(pool.map(lambda p: conflicts(p[0].head, p[1].head), itertools.combinations(items, 2)))
    real = [(i.landed - i.ready) / 60 for i in items]
    print(HEAD)
    print(f"| as it was | {len(items)} | 1.0 | 1×{len(items)} | {statistics.median(real):.0f} / {quantile(real, .95):.0f} / {max(real):.0f} | "
          f"{sum(w <= 45 for w in real)} | {len(items) / (sum(i.around + i.run for i in items) / 3600):.1f} | "
          f"{sum(i.lean + i.agda + i.common for i in items) / len(items):.0f} |")
    for rules in ALL:
        print(f"| {rules.name} | {figures(replay(rules))} |")
    runs = {s: sorted(i.run / 60 for i in items if i.suites == t and i.run) for s, t in (("Lean", change_routes.Suites(True, False)), ("Agda", change_routes.Suites(False, True)))}
    print("\nA run took, in minutes, shortest / median / longest: " + "; ".join(f"{s} {r[0]:.1f} / {statistics.median(r):.1f} / {r[-1]:.1f}" for s, r in runs.items())
          + f". What the queue spent around it: median {statistics.median(i.around for i in items) / 60:.1f}.")
    print("\n| Tested alone because of | changes |\n|---|---|")
    for rules in (I8, APART, AUDIT):
        why = Counter(w for i in items if (w := alone(i, rules)) is not None)
        print(f"| *{rules.name}* | {sum(why.values())}: " + "; ".join(f"{w} {n}" for w, n in why.most_common()) + " |")
    for rules in (AUDIT, BOUND):
        print(f"\n{rules.name}: " + ", ".join(" + ".join(map(str, b)) for b in replay(rules).batches))

    print("\n| Size and wait (rule: all relaxations) | " + HEAD.split("\n")[0].split("|", 2)[2] + "\n|---|---:|---:|---|---|---:|---:|---:|")
    for size in (1, 2, 4, 8):
        for wait in (0, 1, 5, 10) if size == 8 else (5,):
            print(f"| {size}, {wait} min | {figures(replay(replace(AUDIT, size=size, wait=60.0 * wait)))} |")

    print("\n| What is assumed of a batch's cost | one at a time: median, last | all relaxations | saved |\n|---|---|---|---:|")
    for name, cost in (("as above", Cost()), ("nothing for company", Cost(0, 0)), ("3 min for every further member", Cost(1, 180)),
                       ("5 min for every further member", Cost(1, 300)), ("twice the extra compiling", Cost(2, 60)),
                       ("10 min for every further member", Cost(1, 600))):
        a, b = replay(SERIAL, cost), replay(AUDIT, cost)
        ma, mb = (statistics.median((r.landed[i.pr] - i.ready) / 60 for i in items) for r in (a, b))
        print(f"| {name} | {ma:.0f}, {max(a.landed.values()) / 60:.0f} | {mb:.0f}, {max(b.landed.values()) / 60:.0f} | {ma - mb:.0f} |")

    print("\n| Chance that a change fails on the newer main | one at a time: median, runs | batches of 8: median, runs, slower than serial |\n|---|---|---|")
    chances, draws = (0.0, 0.02, 0.05, 0.1, 0.2, 0.3), 40
    with ProcessPoolExecutor(WORKERS, mp_context=get_context("fork")) as many:     # the caches come along
        jobs = [(p, seed) for p in chances for seed in range(draws)]
        rows = dict(zip(jobs, many.map(under_failures, jobs, chunksize=10)))
    for p in chances:
        of = [rows[p, seed] for seed in range(draws)]
        m = [statistics.mean(c) for c in zip(*of)]
        print(f"| {p:.0%} | {m[0]:.0f}, {m[1]:.0f} | {m[2]:.0f}, {m[3]:.0f}, {sum(r[2] > r[0] for r in of) / draws:.0%} |")


def why() -> None:
    items = load()[1]
    count: dict[str, Counter[str]] = {r.name: Counter() for r in ALL[1:]}
    together = [(a, b) for a, b in itertools.combinations(items, 2) if max(a.word, b.word) < min(a.landed, b.landed)]
    for rules in ALL[1:]:
        for a, b in together:
            w = alone(a, rules) or alone(b, rules)
            count[rules.name][f"alone: {w}" if w else apart(a, b, rules) or "may share"] += 1
    print(f"{len(together)} pairs of {len(items) * (len(items) - 1) // 2} were ready at one time.")
    for name, c in count.items():
        print(f"\n**{name}**: " + "; ".join(f"{w} {n}" for w, n in c.most_common(12)))


if __name__ == "__main__":
    MODES: Final[dict[str, Callable[[], None]]] = {"": report, "why": why}
    mode = MODES.get(" ".join(sys.argv[1:]))
    if mode is None:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    mode()
