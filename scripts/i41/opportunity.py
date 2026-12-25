#!/usr/bin/env python3
"""Step I41: how often two or more ready Lean changes would land together if the two lists were no obstacle, and what it saves.

    scripts/i41/opportunity.py > tables               reads rounds.json; no git, no network, a minute
    scripts/i41/opportunity.py --facts > rounds.json   from the recorded rounds; needs a full clone

The scheduler and the clock are those of step I36, unchanged. Two things vary by themselves: whether the lists may be shared,
and whether four changes must be ready or two are enough. Lean and Agda never share a run (Tim, 25 December).
"""
from __future__ import annotations

import functools
import gzip
import itertools
import json
import statistics
import sys
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, replace
from multiprocessing import get_context
from pathlib import Path
from typing import Any, Final

sys.dont_write_bytecode = True
HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / x) for x in ("i36", "i35", "i27", ".")]
import change_routes      # noqa: E402
import integrate          # noqa: E402
import pilot              # noqa: E402  scripts/i36
import replay             # noqa: E402  scripts/i35
from facts import Change, Minutes, RuleName      # noqa: E402

# A copy, so that this needs no Lean. A test holds it to reconcile.WHITELIST.
SHARED: Final = frozenset({"Audit/InventoryExamples.lean", "Cleap/Bridge/AuditAllImports.lean"})
APART: Final[RuleName] = "apart"
JOINED: Final[RuleName] = "generated"          # I36's name for the rule; here the two lists alone, and its file isn't read
RULES: Final[dict[RuleName, replay.Rules]] = {APART: replay.APART, JOINED: replace(replay.APART, name="no common file but the two lists", common=SHARED)}
FILES: Final = {"24 December": ("i35/round-3.18.json", "i36/round-later.json"), "25 December": ("i41/round-3.20.json.gz",)}
NONE: Final = Minutes(0.0, 0.0, 0.0)           # runner minutes aren't looked at
AROUND: Final = 84.0                           # what the queue spends around a run (scripts/batch_pilot.py)


def read(name: str) -> list[dict[str, Any]]:
    path = HERE.parent / name
    data = json.loads(gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_text())
    out: list[dict[str, Any]] = data["landings"]
    return out


def take(name: str) -> dict[str, Any]:
    """One round, in a process of its own: the functions of replay.py read their round through `replay.load`."""
    data = [l for f in FILES[name] for l in read(f)]
    origin = min(replay.at(l["opened"]) for l in data)
    code = [l for l in data if not change_routes.suites(integrate.tree_diff(f"{l['merge']}^1", l["merge"], cwd=replay.ROOT)).none]
    when = {l["pr"]: (replay.at(l["merged"]) - origin).total_seconds() for l in code}
    items, full, thin = list[replay.Item](), dict[int, float](), list[int]()
    for l in code:
        if l["run"] is None or not any(e["event"] == "Ready" for e in l["events"]):
            thin.append(l["pr"])
            continue
        items.append(replay.item(l, origin, 0.0, when))
        full[l["pr"]] = (max(replay.at(j["completed_at"]) for j in l["run"]["jobs"]) - replay.at(l["run"]["created"])).total_seconds()

    @functools.cache
    def load() -> tuple[Any, tuple[replay.Item, ...], tuple[int, ...]]:
        return origin, tuple(items), tuple(thin)
    setattr(replay, "load", load)
    # Each change lands on a run on the newest `main`, since GitHub demands it. So every landing takes its whole run, also those
    # that landed in a batch or on the run that made them ready.
    changes = [Change(i.pr, i.suites.lean, i.suites.agda, i.ready, i.word, tuple(sorted(i.needs)), i.lag, i.landed, AROUND, full[i.pr], full[i.pr],
                      False, 0.0, NONE, NONE, NONE, {n: replay.alone(i, r) for n, r in RULES.items()}) for i in items]
    apart = {n: [(a.pr, b.pr, w) for a, b in itertools.permutations(items, 2) if (w := replay.apart(a, b, r)) is not None] for n, r in RULES.items()}
    return {"thin": thin, "changes": [asdict(c) for c in changes], "apart": apart}


@functools.cache
def rounds() -> dict[str, pilot.Round]:
    out: dict[str, pilot.Round] = {}
    for name, r in json.loads((HERE / "rounds.json").read_text()).items():
        assert not r["thin"], r["thin"]
        changes = tuple(Change(**{**c, "needs": tuple(c["needs"]), "tested": NONE, "own": NONE, "push": NONE}) for c in r["changes"])
        out[name] = pilot.Round(name, changes, {k: {(a, b): w for a, b, w in v} for k, v in r["apart"].items()})
    return out


FOUR: Final = pilot.Policy("four", 4, gate=pilot.Gate.SHAREABLE, streams="same")      # what the live tool asks: four that needn't go alone
TWO: Final = pilot.Policy("two", 4, gate=pilot.Gate.NONE, streams="same")              # two that fit are enough
POLICIES: Final = (("one at a time", pilot.SERIAL), ("four ready, lists apart", FOUR), ("two ready, lists apart", TWO),
                   ("four ready, lists shared", replace(FOUR, rule=JOINED)), ("two ready, lists shared", replace(TWO, rule=JOINED)))


def met(r: pilot.Round, rule: RuleName) -> int:
    """Pairs of Lean changes that waited at the same time in the record and may share a run."""
    lean = [c for c in r.changes if c.lean and not c.agda and c.alone[rule] is None]
    return sum(max(a.word, b.word) < min(a.landed, b.landed) and b.pr not in a.needs and a.pr not in b.needs
               and (a.pr, b.pr) not in r.apart[rule] and (b.pr, a.pr) not in r.apart[rule] for a, b in itertools.combinations(lean, 2))


def table(r: pilot.Round, cases: tuple[tuple[pilot.Price, float], ...], draws: int) -> None:
    lean = {c.pr for c in r.changes if c.lean and not c.agda}
    free = [c for c in r.changes if c.pr in lean and c.alone[APART] is None]
    print(f"\n### {r.name}: {len(r.changes)} changes with code, {len(lean)} of them Lean only\n\n{len(free)} Lean changes needn't be tested alone. "
          f"Pairs of these that waited together and may share a run: {met(r, APART)} with the lists apart, {met(r, JOINED)} with them shared.")
    for price, red in cases:
        worlds = [pilot.World()] if red == 0 else [pilot.draw(r, red, pilot.Failures.INDEPENDENT, k, transient=False) for k in range(draws)]
        print(f"\nA further member costs {price.each:.0f} s; {red:.0%} of the changes fail" + (f" (means of {draws} draws)" if red else "") + ".\n\n"
              "| Rule | Batches | of Lean | Lean changes in them | Runs | Queue busy, min | Wait of all, median / longest | of Lean, median |\n|---|---:|---:|---:|---:|---:|---|---:|")
        for name, p in POLICIES:
            rows = []
            for w in worlds:
                o = pilot.replay(r, p, w, price)
                several = [b for b in o.landings if len(b) > 1]
                ready = {c.pr: c.ready for c in r.changes}
                waits = {n: (t - ready[n]) / 60 for n, t in o.landed.items()}
                mine = [b for b in several if set(b) <= lean]
                rows.append((len(several), len(mine), sum(map(len, mine)), len(o.tests), o.busy / 60, statistics.median(waits.values()), max(waits.values()),
                             statistics.median(v for n, v in waits.items() if n in lean)))
            m = [statistics.mean(x) for x in zip(*rows)]
            d = 1 if red else 0
            print(f"| {name} | {m[0]:.{d}f} | {m[1]:.{d}f} | {m[2]:.{d}f} | {m[3]:.{d}f} | {m[4]:.0f} | {m[5]:.0f} / {m[6]:.0f} | {m[7]:.0f} |", flush=True)


def main() -> int:
    if sys.argv[1:] == ["--facts"]:
        with ProcessPoolExecutor(2, mp_context=get_context("spawn")) as pool:
            json.dump(dict(zip(FILES, pool.map(take, FILES))), sys.stdout, separators=(",", ":"))
        print()
        return 0
    if sys.argv[1:]:
        print(__doc__, file=sys.stderr)
        return 2
    calm = pilot.Price(each=0.0)
    for r in rounds().values():
        table(r, ((calm, 0.0), (replace(calm, each=60.0), 0.0), (calm, 0.02), (calm, 0.1)), 100)
    return 0


if __name__ == "__main__":
    sys.exit(main())
