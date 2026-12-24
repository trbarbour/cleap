#!/usr/bin/env python3
"""Step I27: the round of 24 December (doc/integration/merge-log.md 3.17) replayed, serially and with mixed pairs.

Reads round-3.17.json beside it and the commits of a full clone. No network. Prints Markdown. Usage:

    scripts/i27/replay.py            the replay, under a minute
    scripts/i27/replay.py census     which landings since the Agda stream began could have been in a pair

The replay keeps what was recorded of each change: when it could be chosen, how long its own suite took, and what the queue
spent before and after its run, the slips included. So serial service comes out as recorded, to the second, and only the
pairing changes. The trees are made for real: `main` is rebuilt landing by landing in the order of each scenario.
"""
from __future__ import annotations

import functools
import json
import os
import re
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable, Mapping
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any, Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import change_routes   # noqa: E402
import integrate       # noqa: E402
import pair            # noqa: E402

ROOT: Final = str(Path(__file__).resolve().parents[2])
SHARED_JOBS: Final = ("changes", "scripts", "all green")      # what a run has once, whichever suites it runs
LOOK: Final = 45.0      # seconds from a landing to the next choice: the queue's own "Selected" comes 35 to 76 s after it


def at(s: str) -> datetime:
    return datetime.fromisoformat(s)


@dataclass(frozen=True)
class Item:
    pr: int
    stream: str                  # "lean" or "agda"
    head: str                    # the reviewed head that became ready
    merge: str                   # the recorded landing
    first_ready: float           # all times: seconds from the origin
    ready: float                 # the last time it became ready: its age in the queue
    available: float             # ready, and no longer held back by the integrator
    landed: float
    before: float                # from being next (and available) to the start of its run
    run: float                   # the run, but for its last job
    verdict: float               # that job
    after: float                 # from the verdict to the landing
    direct: bool                 # it landed on its first run, being up to date
    runner: float                # runner minutes of the landing run
    shared: float                # of these, the jobs that every run has
    after_landing: tuple[int, float] | None = None    # may be chosen only so long after that change has landed


@dataclass(frozen=True)
class Scenario:
    name: str
    pairs: bool = True
    rules: pair.Rules | None = pair.PROPOSED     # None: any Lean change with any Agda change
    second_overtake: bool = False                # may a change be passed by a second passenger?
    overhead: float = 180.0                      # a pair's own cost: build it, read its diff, open its pull request
    contention: float = 30.0                     # more waiting for machines, in a run of 14 jobs
    dependents_move: bool = False


@dataclass(frozen=True)
class Result:
    landed: Mapping[int, float]
    services: tuple[tuple[int, ...], ...]        # what each run was for; a pair that failed is negative
    refusals: tuple[tuple[int, int, tuple[str, ...]], ...]
    runner: float
    other_files: tuple[int, ...]                 # the changes whose suite saw other files than in the recorded round
    final_tree: str


def load() -> tuple[datetime, list[Item]]:
    data = json.loads(Path(__file__).with_name("round-3.17.json").read_text())
    origin = at("2026-12-24T09:50:00Z")
    out: list[Item] = []
    previous = origin
    for l in data["landings"]:
        merged = at(l["merged"])
        stream = pair.STREAM.get(change_routes.suites(files_of(l["merge"])))
        if stream is None:
            previous = merged       # documentation: no suite, before the first package
            continue
        out.append(item(l, stream, origin, previous))
        previous = merged
    return origin, out


def item(l: dict[str, Any], stream: str, origin: datetime, previous: datetime) -> Item:
    def s(t: datetime) -> float:
        return (t - origin).total_seconds()
    ready = [e for e in l["events"] if e["event"] == "Ready"]
    holds = [e for e in l["events"] if e["event"] in ("Blocked", "Unblocked")]
    assert not holds or holds[-1]["event"] == "Unblocked", f"#{l['pr']} landed while blocked"
    free = [at(ready[-1]["at"])] + [at(e["at"]) for e in holds if e["event"] == "Unblocked"]
    jobs = [j for j in l["run"]["jobs"] if j["conclusion"] != "skipped"]
    minutes = {j["name"]: (at(j["completed_at"]) - at(j["started_at"])).total_seconds() / 60 for j in jobs}
    start, merged, available = at(l["run"]["created"]), at(l["merged"]), max(free)
    body = max(at(j["completed_at"]) for j in jobs if j["name"] != integrate.REQUIRED_CHECK)
    green = next(at(j["completed_at"]) for j in jobs if j["name"] == integrate.REQUIRED_CHECK)
    direct = start < available
    begun = max(available, previous)
    return Item(l["pr"], stream, ready[-1]["head"], l["merge"], s(at(ready[0]["at"])), s(at(ready[-1]["at"])), s(available), s(merged),
                (begun if direct else start).timestamp() - begun.timestamp(), 0 if direct else (body - start).total_seconds(),
                0 if direct else (green - body).total_seconds(), (merged - (begun if direct else green)).total_seconds(), direct,
                sum(minutes.values()), sum(v for k, v in minutes.items() if k in SHARED_JOBS))


# ---------------------------------------------------------------------------------------------------------------
# The trees.

@functools.lru_cache(maxsize=None)
def files_of(merge: str) -> frozenset[str]:
    return integrate.tree_diff(f"{merge}^1", merge, cwd=ROOT)


@functools.lru_cache(maxsize=None)
def suite_files(rev: str, stream: str) -> int:
    """The files that a suite may read, as one value."""
    lines = integrate.git("ls-tree", "-r", rev, cwd=ROOT).splitlines()
    kinds = {stream, "shared", "unknown"}
    return hash(frozenset(l for l in lines if change_routes.kind_of(l.split("\t", 1)[1]) in kinds))


@functools.lru_cache(maxsize=None)
def land(main: str, head: str, recorded: str) -> tuple[str, frozenset[str]]:
    """`main` with the change merged, and the conflicts. A conflict is resolved as the recorded landing resolved it; that is
    right as long as the changes that touch the file land in the recorded order, which `replay` checks at the end."""
    m = integrate.text_merge([main, head], cwd=ROOT)
    tree = m.tree
    if m.conflicted:
        with tempfile.TemporaryDirectory() as d:
            env = {**os.environ, "GIT_INDEX_FILE": os.path.join(d, "index")}

            def run(*args: str, text: str | None = None) -> str:
                return subprocess.run(["git", *args], cwd=ROOT, env=env, input=text, capture_output=True, text=True, check=True).stdout.strip()
            run("read-tree", tree)
            run("update-index", "--index-info", text="".join(
                run("ls-tree", recorded, p) + "\n" for p in sorted(m.conflicted)))
            tree = run("write-tree")
    date = integrate.git("show", "-s", "--format=%cI", main, cwd=ROOT)
    new = integrate.git("commit-tree", tree, "-p", main, "-p", head, "-m", "replay", cwd=ROOT,
                        env={**pair.IDENTITY, "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date})
    return new, m.conflicted


@functools.lru_cache(maxsize=None)
def rebuilds(tip: str, files: frozenset[str]) -> frozenset[str]:
    return integrate.rebuild_set(tip, files)


@functools.lru_cache(maxsize=None)
def may_pair(main: str, front: Item, other: Item, passed_twice: frozenset[int], rules: pair.Rules) -> tuple[str, ...]:
    """pair.eligible on the real trees; () when eligible. Readiness, review and authorisation held for every change here."""
    lean, agda = (front, other) if front.stream == "lean" else (other, front)
    first, c1 = land(main, lean.head, lean.merge)
    tip, c2 = land(first, agda.head, agda.merge)
    a, b = (pair.Change(i.pr, i.head, files_of(i.merge), pair.Review(i.head, True, ""), True,
                        rebuilds=rebuilds(tip, files_of(i.merge)) if i.stream == "lean" else frozenset()) for i in (lean, agda))
    own = pair.own_directories(main, tip, a.files | b.files, cwd=ROOT)
    got = pair.eligible(a, b, base_red=None, front=front.pr, overtaken=passed_twice, conflicted=c1 | c2, own=own, rules=rules)
    return got.why if isinstance(got, pair.Refused) else ()


# ---------------------------------------------------------------------------------------------------------------
# The queue.

WORKERS: Final = 4
AHEAD: Final = 471     # the integrator put it first, with a reason (the Agda check itself)


def replay(items: list[Item], base: str, sc: Scenario, fails: Callable[[int], bool] = lambda k: False) -> Result:
    """`fails(k)`: whether the k-th pair is red. A pair that fails costs its whole run and lands nothing; then each of its
    two changes is tested alone, with no other partner either (B7; `tried` of pair.eligible)."""
    waiting = {i.pr: i for i in items}
    landed: dict[int, float] = {}
    passes: dict[int, int] = dict.fromkeys(waiting, 0)
    services: list[tuple[int, ...]] = []
    refusals: list[tuple[int, int, tuple[str, ...]]] = []
    alone: set[int] = set()      # the changes of the pairs that failed
    now, main, runner, attempts = 0.0, base, 0.0, 0
    other_files: list[int] = []

    def available(i: Item) -> float:
        if sc.dependents_move and i.after_landing is not None:
            on, lag = i.after_landing
            return landed[on] + lag if on in landed else float("inf")
        return i.available

    def age(i: Item) -> tuple[bool, float]:
        return i.pr != AHEAD, min(i.ready, available(i))
    while waiting:
        choice = max(now + LOOK, min(map(available, waiting.values())))
        ready = sorted((i for i in waiting.values() if available(i) <= choice), key=age)
        front, partner = ready[0], None
        others = [i for i in ready if i.stream != front.stream and i.pr not in alone]
        if sc.pairs and not front.direct and front.pr not in alone and others:
            partner = others[0]
            twice = frozenset(i.pr for i in ready[1:ready.index(partner)] if passes[i.pr] and not sc.second_overtake)
            why = may_pair(main, front, partner, twice, sc.rules) if sc.rules is not None else ()
            if why:
                refusals.append((front.pr, partner.pr, why))
                partner = None
        group = [front] if partner is None else [front, partner]
        now = max(now, max(map(available, group))) + max(i.before for i in group) + max(i.run for i in group) + max(i.verdict for i in group)
        runner += sum(i.runner for i in group) - min(i.shared for i in group) * (len(group) - 1)
        if partner is not None:
            now += sc.overhead + sc.contention
            attempts += 1
            if fails(attempts - 1):
                alone.update(i.pr for i in group)
                services.append((-front.pr, -partner.pr))
                continue
        now += max(i.after for i in group)
        for i in ready[1:]:
            if any(age(g) > age(i) for g in group if g.pr != i.pr) and i not in group:
                passes[i.pr] += 1
        for i in sorted(group, key=lambda i: i.stream, reverse=True):     # Lean first, as pair.build
            main, _ = land(main, i.head, i.merge)
            landed[i.pr] = now
            del waiting[i.pr]
        other_files += [i.pr for i in group if suite_files(main, i.stream) != suite_files(i.merge, i.stream)]
        services.append(tuple(i.pr for i in group))
    for n in alone:
        assert sum(n in map(abs, s) for s in services) == 2, f"#{n}: not one failed pair and then one run of its own"
    return Result(landed, tuple(services), tuple(refusals), runner, tuple(other_files), integrate.git("rev-parse", f"{main}^{{tree}}", cwd=ROOT))


# ---------------------------------------------------------------------------------------------------------------
# The figures.

def quantile(xs: list[float], q: float) -> float:
    """The smallest value that at least the share q doesn't exceed."""
    ys = sorted(xs)
    return ys[max(0, -int(-q * len(ys) // 1) - 1)]


def waits(items: list[Item], landed: Mapping[int, float], clock: str) -> list[float]:
    return [(landed[i.pr] - getattr(i, clock)) / 60 for i in items]


def spread(xs: list[float]) -> str:
    return f"{statistics.median(xs):.0f} / {quantile(xs, 0.9):.0f} / {max(xs):.0f} / {sum(x <= 45 for x in xs)}"


HEAD: Final = ("| Scenario | Pairs landed | From the latest readiness: median / 90% / longest / within 45 | From the first | Mean, from the latest |"
               " Last landing after | Runner min |\n|---|---|---|---|---|---|---|")


def row(name: str, items: list[Item], r: Result) -> str:
    a, b = waits(items, r.landed, "ready"), waits(items, r.landed, "first_ready")
    return (f"| {name} | {sum(len(s) == 2 and s[0] > 0 for s in r.services)} | {spread(a)} | {spread(b)} | {statistics.mean(a):.1f} | "
            f"{(max(r.landed.values())) / 60:.0f} min | {r.runner:.0f} |")


def every_outcome(items: list[Item], base: str, sc: Scenario) -> list[tuple[tuple[bool, ...], float, float]]:
    """Every pattern of red pairs, with the mean wait and the runner minutes that it gives."""
    def one(bits: tuple[bool, ...]) -> tuple[bool, Result]:
        asked = [0]

        def fails(k: int) -> bool:
            asked[0] = max(asked[0], k + 1)
            return k < len(bits) and bits[k]
        r = replay(items, base, sc, fails)
        return asked[0] > len(bits), r
    out: list[tuple[tuple[bool, ...], float, float]] = []
    todo: list[tuple[bool, ...]] = [()]
    with ThreadPoolExecutor(WORKERS) as pool:
        while todo:
            step = list(zip(todo, pool.map(one, todo)))
            todo = [(*bits, red) for bits, (more, _) in step if more for red in (False, True)]
            out += [(bits, statistics.mean(waits(items, r.landed, "ready")), r.runner) for bits, (more, r) in step if not more]
    return out


SERIAL: Final = Scenario("serial", pairs=False)
TODAY: Final = Scenario("pairs, today's classes", rules=pair.TODAY)
CAUTIOUS: Final = Scenario("pairs, cautious")
BOUND: Final = Scenario("bound: any Lean with any Agda change, free of cost", rules=None, second_overtake=True, overhead=0, contention=0,
                        dependents_move=True)


def report() -> None:
    origin, items = load()
    base = integrate.git("rev-parse", f"{items[0].merge}^1", cwd=ROOT)
    by = {i.pr: i for i in items}
    # What the integrator did between these landings, for the bound: REP5 (465) was joined with REP4 (464) and tested again;
    # REP7 (466) was joined on REP5's branch and was ready a minute after REP5 landed; I24 (472) needed no join.
    free = [replace(i, after_landing=(464, i.available - by[464].landed)) if i.pr == 465 else
            replace(i, after_landing=(465, i.available - by[465].landed)) if i.pr == 466 else
            replace(i, available=i.ready) if i.pr == 472 else i for i in items]
    serial = replay(items, base, SERIAL)
    assert [s[0] for s in serial.services] == [i.pr for i in items], f"another order: {serial.services}"
    assert all(abs(serial.landed[i.pr] - i.landed) < 1 for i in items), "serial service isn't as recorded"
    final = integrate.git("rev-parse", f"{items[-1].merge}^{{tree}}", cwd=ROOT)
    assert not serial.other_files and serial.final_tree == final, "the replay's trees aren't the recorded ones"
    print(f"Serial service comes out as recorded: {len(items)} landings, the same order, each time to the second, the same final tree.\n")

    print(HEAD)
    results: dict[str, Result] = {}
    for sc in (SERIAL, TODAY, CAUTIOUS, BOUND):
        its = free if sc is BOUND else items
        r = results[sc.name] = replay(its, base, sc)
        assert r.final_tree == final, sc.name
        print(row(sc.name, items, r))
    print("\nIn every scenario the final tree is the recorded one. Changes whose suite would have seen other files than in the recorded "
          "round: " + "; ".join(f"{n}: {', '.join(map(str, r.other_files)) or 'none'}" for n, r in results.items()) + ".\n")
    print("| Change | Stream | Ready | " + " | ".join(results) + " |\n|---|---|---|" + "---|" * len(results))
    for i in items:
        print(f"| {i.pr} | {i.stream} | {origin + timedelta(seconds=i.ready):%H:%M} | " + " | ".join(
            f"{origin + timedelta(seconds=r.landed[i.pr]):%H:%M}" for r in results.values()) + " |")
    for name in (CAUTIOUS.name, BOUND.name):
        print(f"\n{name}: " + ", ".join(" + ".join(map(str, s)) for s in results[name].services))
    print("\nRefused, under the cautious rules:\n")
    for a, b, why in results[CAUTIOUS.name].refusals:
        print(f"- {a} with {b}: {'; '.join(why)}")
    assert not [s for s in results[TODAY.name].services if len(s) == 2]

    lean = [i for i in items if i.stream == "lean"]
    agda = [i for i in items if i.stream == "agda"]
    both = [(max(a.run, b.run) / 60, min(a.run, b.run) / 60) for a in lean for b in agda if not b.direct]
    print(f"\nA pair's run is the longer of its two suites: over all {len(both)} pairs of one Lean and one Agda change {statistics.mean(x for x, _ in both):.1f} min, "
          f"against {statistics.mean(x for x, _ in both) + statistics.mean(y for _, y in both):.1f} for the two apart.")

    print("\n| What is assumed | Mean wait, serial | Cautious pairs | Saved | Pairs |\n|---|---|---|---|---|")
    usual = statistics.median(i.before for i in items if not i.direct)
    cases: list[tuple[str, list[Item], Scenario]] = [("as recorded", items, CAUTIOUS)]
    cases += [(f"a pair's own cost is {m} min and not 3", items, replace(CAUTIOUS, overhead=60.0 * m)) for m in (0, 1, 5, 8, 10)]
    cases += [
        ("the runs of a pair wait 2 min for machines and not 0.5", items, replace(CAUTIOUS, contention=120.0)),
        ("a change can be chosen once it is ready: the integrator's holds left out", [replace(i, available=i.ready) for i in items], CAUTIOUS),
        ("each change can be chosen 5 min later than recorded", [replace(i, available=i.available + 300) for i in items], CAUTIOUS),
        ("each can be chosen 5 min earlier, not before it was ready", [replace(i, available=max(i.ready, i.available - 300)) for i in items], CAUTIOUS),
        ("no slip: before each run the usual time at most", [replace(i, before=min(i.before, usual)) for i in items], CAUTIOUS)]

    def line(case: tuple[str, list[Item], Scenario]) -> str:
        name, its, sc = case
        x, y = replay(its, base, SERIAL), replay(its, base, sc)
        a, b = (statistics.mean(waits(items, r.landed, "ready")) for r in (x, y))
        return f"| {name} | {a:.1f} | {b:.1f} | {a - b:.1f} | {sum(len(s) == 2 for s in y.services)} |"
    with ThreadPoolExecutor(WORKERS) as pool:
        print("\n".join(pool.map(line, cases)))

    alone = statistics.mean(waits(items, serial.landed, "ready"))
    patterns = every_outcome(items, base, CAUTIOUS)
    print(f"\n{len(patterns)} patterns of red pairs, with at most {max(len(b) for b, _, _ in patterns)} pairs tried.\n\n"
          "| Chance that a pair is red | Mean wait | Chance that the round is slower than serial | Runner min |\n|---|---|---|---|")
    for p in (0.0, 0.05, 0.1, 0.25, 0.5, 1.0):
        w = [p ** sum(b) * (1 - p) ** (len(b) - sum(b)) for b, _, _ in patterns]
        assert abs(sum(w) - 1) < 1e-9
        print(f"| {p:.0%} | {sum(x * m for x, (_, m, _) in zip(w, patterns)):.1f} | {sum(x for x, (_, m, _) in zip(w, patterns) if m > alone):.0%} | "
              f"{sum(x * u for x, (_, _, u) in zip(w, patterns)):.0f} |")


def census() -> None:
    """Every landing since the first Agda change (PR 372, 23 December) up to the end of this round."""
    end = json.loads(Path(__file__).with_name("round-3.17.json").read_text())["landings"][-1]["merge"]
    first = "1aa1637"
    lines = integrate.git("log", "--first-parent", "--reverse", "--format=%H %s", f"{first}^1..{end}", cwd=ROOT).splitlines()
    count: dict[str, int] = {}
    left: dict[str, int] = {"today": 0, "proposed": 0}
    print("| Lean landing | Modules rebuilt | Kept out today by | Under the proposed rule by |\n|---|---|---|---|")
    for l in lines:
        sha, subject = l.split(" ", 1)
        files = files_of(sha)
        s = change_routes.suites(files)
        stream = pair.STREAM.get(s, "documents" if s.none else "both suites")
        if stream == "agda" and any(pair.excluded(p, frozenset(), pair.PROPOSED) for p in files):
            stream = "agda, but for its check or pin"
        count[stream] = count.get(stream, 0) + 1
        if stream != "lean":
            continue
        n, own = len(rebuilds(sha, files)), pair.own_directories(f"{sha}^1", sha, files, cwd=ROOT)

        def why(rules: pair.Rules) -> str:
            w = {pair.excluded(p, own, rules) for p in files} - {None}
            w |= {"near the root"} if n >= integrate.NEAR_ROOT else set()
            w |= {"the memo comparison"} if integrate.memo_touched(sorted(files), integrate.memo_paths()) else set()
            return ", ".join(sorted(str(x) for x in w))
        a, b = why(pair.TODAY), why(pair.PROPOSED)
        left["today"] += not a
        left["proposed"] += not b
        m = re.search(r"#(\d+)", subject)
        print(f"| {m.group(1) if m else sha[:8]} | {n} | {a or '-'} | {b or '-'} |")
    print(f"\nLandings by suite: {count}. Lean landings that no class keeps out: {left}.")


if __name__ == "__main__":
    if sys.argv[1:] == ["census"]:
        census()
    elif sys.argv[1:]:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    else:
        report()
