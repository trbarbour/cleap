#!/usr/bin/env python3
"""Step I36: a recorded round as plain facts, so that the replay needs neither git nor the network.

    scripts/i36/facts.py > scripts/i36/facts.json      needs a full clone and `lake` on the PATH; a minute

Everything about who may share a batch comes from the functions of scripts/i35/replay.py, unchanged. Two rounds are written:
`reviewed`, the 45 changes of REPORT-I35, and `day`, the same and the changes that landed after them up to PR 557.
"""
from __future__ import annotations

import functools
import itertools
import json
import sys
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
from datetime import datetime
from multiprocessing import get_context
from pathlib import Path
from typing import Any, Final, Literal, TypedDict

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "i35"), str(HERE.parent / "i27"), str(HERE.parent)]
import change_routes      # noqa: E402
import integrate          # noqa: E402
import replay             # noqa: E402

RuleName = Literal["apart", "generated", "audit"]
RULES: Final[dict[RuleName, replay.Rules]] = {
    "apart": replay.APART, "generated": replace(replay.APART, name="no common file but the generated lists", common=replay.GENERATED), "audit": replay.AUDIT}
FILES: Final = {"reviewed": ("i35/round-3.18.json",), "day": ("i35/round-3.18.json", "i36/round-later.json")}


@dataclass(frozen=True)
class Minutes:
    """Runner minutes of one run: of the Lean jobs, of the Agda jobs, and of the jobs that every run has."""
    lean: float
    agda: float
    common: float


@dataclass(frozen=True)
class Change:
    pr: int
    lean: bool
    agda: bool
    ready: float                     # seconds from the round's origin, as in replay.Item
    word: float
    needs: tuple[int, ...]
    lag: float
    landed: float
    around: float
    run: float                       # what its landing waited for; 0: it landed on the run that made it ready
    full: float                      # how long that run took in any case
    early: bool                      # an early build had been made for it
    build: float                     # seconds of the job that builds; 0: it has none
    tested: Minutes                  # the run it landed on
    own: Minutes                     # the run on its own head, before it was ready
    push: Minutes                    # main's run after it
    alone: dict[RuleName, str | None] = field(hash=False)


class Round(TypedDict):
    origin: str
    unknown: list[int]
    changes: list[dict[str, Any]]
    apart: dict[RuleName, list[tuple[int, int, str]]]     # a before b: why they may not share a batch


def minutes(jobs: dict[str, float]) -> Minutes:
    agda = sum(v for k, v in jobs.items() if k.startswith("agda"))
    common = sum(v for k, v in jobs.items() if k in replay.SHARED_JOBS)
    return Minutes(round((sum(jobs.values()) - agda - common) / 60, 2), round(agda / 60, 2), round(common / 60, 2))


def take(name: str) -> Round:
    """In a process of its own, because the functions of replay.py read their round through `replay.load`."""
    data = [l for f in FILES[name] for l in json.loads((HERE.parent / f).read_text())["landings"]]
    costs = {l["pr"]: l for l in json.loads((HERE / "costs.json").read_text())["landings"]}
    origin = replay.at(data[0]["opened"])
    code = [l for l in data if not change_routes.suites(integrate.tree_diff(f"{l['merge']}^1", l["merge"], cwd=replay.ROOT)).none]
    when = {l["pr"]: (replay.at(l["merged"]) - origin).total_seconds() for l in code}
    items: list[replay.Item] = []
    raw: list[dict[str, Any]] = []
    unknown: list[int] = []
    previous = 0.0
    for l in code:
        if l["run"] is None or not any(e["event"] == "Ready" for e in l["events"]):
            unknown.append(l["pr"])
        else:
            items.append(replay.item(l, origin, previous, when))
            raw.append(l)
        previous = when[l["pr"]]

    @functools.cache
    def load() -> tuple[datetime, tuple[replay.Item, ...], tuple[int, ...]]:
        return origin, tuple(items), tuple(unknown)
    setattr(replay, "load", load)
    with ThreadPoolExecutor(4) as pool:                  # fill the caches: each is a git merge
        list(pool.map(lambda i: replay.rebuilds(i.merge), items))
        list(pool.map(lambda p: replay.conflicts(p[0].head, p[1].head), itertools.permutations(items, 2)))
    changes: list[Change] = []
    for i, l in zip(items, raw):
        def length(j: dict[str, Any]) -> float:
            return (replay.at(j["completed_at"]) - replay.at(j["started_at"])).total_seconds()
        jobs = {j["name"]: length(j) for j in l["run"]["jobs"] if j["conclusion"] != "skipped"}
        full = (max(replay.at(j["completed_at"]) for j in l["run"]["jobs"]) - replay.at(l["run"]["created"])).total_seconds()
        c = costs[i.pr]
        tested = minutes(jobs)
        changes.append(Change(i.pr, i.suites.lean, i.suites.agda, i.ready, i.word, tuple(sorted(i.needs)), i.lag, i.landed, i.around, i.run,
                              full, any(e["event"] == "Shadow" for e in l["events"]), jobs.get("build", 0.0), tested,
                              minutes(c["own"]) if c["own"] else tested, minutes(c["push"]) if c["push"] else tested,
                              {n: replay.alone(i, r) for n, r in RULES.items()}))
    apart: dict[RuleName, list[tuple[int, int, str]]] = {
        n: [(a.pr, b.pr, w) for a, b in itertools.permutations(items, 2) if (w := replay.apart(a, b, r)) is not None] for n, r in RULES.items()}
    return {"origin": origin.isoformat(), "unknown": unknown, "changes": [asdict(c) for c in changes], "apart": apart}


def main() -> int:
    if len(sys.argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    with ProcessPoolExecutor(2, mp_context=get_context("spawn")) as pool:
        out = dict(zip(FILES, pool.map(take, FILES)))
    json.dump(out, sys.stdout, separators=(",", ":"))
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
