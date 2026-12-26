#!/usr/bin/env python3
"""Step M49: checks the runs of `m49` without Lean, and compares the ways.

    summary.py DIR

DIR is what `run.sh` made. All numbers are put into the guards here, and the work of each way must be within its budget. A prefix that finds numbers must
have the first ones that the boxes alone find, and one that fails must leave `dive` the rest."""
import importlib.util
import sys
from collections import Counter
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m40summary", HERE.parent / "m40" / "summary.py")
assert spec and spec.loader
m40: Any = importlib.util.module_from_spec(spec)
sys.modules["m40summary"] = m40
spec.loader.exec_module(m40)

PREFIXES = (0, 20, 200, 2000)
TOTALS = {30000: 833, 3000: 83}
WAYS = [w for t, s in TOTALS.items() for w in (*(f"turns-{p}-{t}" for p in PREFIXES), f"boxes-{t}", f"splits-{s}")] + ["full", "stop"]
type Key = tuple[str, str]


class Run(NamedTuple):
    proposal: str
    origin: str
    tried: int
    steps: int
    splits: int
    numbers: tuple[int, ...]

    @property
    def found(self) -> bool:
        return self.proposal == "numbers"


def replay(path: Path, asked: dict[Key, Any]) -> dict[Key, dict[str, Run]]:
    out: dict[Key, dict[str, Run]] = {}
    for text in path.open():
        name, value, way, proposal, origin, tried, steps, splits, says, ys = text.rstrip("\n").split("\t")
        numbers = tuple(map(int, ys.split(","))) if ys != "-" else ()
        assert (proposal == "numbers") == bool(numbers) == (origin != "-"), text
        if numbers:
            assert asked[name, value].fails(list(numbers)) is None and value in ("any", str(numbers[0])), text
            assert says == f"result {numbers[0]} at {list(numbers)}", text
        else:
            assert says == "-", text
        out.setdefault((name, value), {})[way] = Run(proposal, origin, int(tried), int(steps), int(splits), numbers)
    for key, r in out.items():
        assert list(r) == WAYS, key
        assert not r["stop"].found
        for total, steps_ in TOTALS.items():
            boxes, dive = r[f"boxes-{total}"], r[f"turns-0-{total}"]
            assert boxes.tried <= total and dive.tried == 0 and r[f"splits-{steps_}"].steps <= r["stop"].steps + steps_
            for p in PREFIXES:
                x = r[f"turns-{p}-{total}"]
                assert x.tried + 15 * x.steps <= total and x.tried <= p, key
                hit = boxes.found and boxes.tried <= p
                assert (x.origin == "boxes") == hit, key
                if hit:
                    assert (x.numbers, x.tried, x.steps) == (boxes.numbers, boxes.tried, 0), key
                elif dive.steps <= (total - x.tried) // 15 and dive.proposal != "spent":
                    assert (x.proposal, x.numbers, x.steps) == (dive.proposal, dive.numbers, dive.steps), key
    return out


def spread(xs: Iterable[float]) -> str:
    s = sorted(xs)
    return f"median {s[len(s) // 2]:g}, 95% {s[len(s) * 95 // 100]:g}, 99% {s[len(s) * 99 // 100]:g}, most {s[-1]:g}, all {sum(s):.0f}" if s else "none"


def names(keys: Iterable[Key]) -> str:
    ks = [k[0] if k[1] == "any" else f"{k[0]}={k[1]}" for k in keys]
    return f"{len(ks)} {ks[:12]}"


def show(title: str, all_: dict[Key, dict[str, Run]], times: dict[Key, dict[str, int]]) -> None:
    print(f"\n== {title}: {len(all_)} requests that step M30 leaves open")

    def late(k: Key, way: str) -> float:
        """Microseconds after step M30's stop."""
        return (times[k][way] - (times[k]["stop"] if way == "full" or way.startswith("splits") else 0)) / 1000

    for way in WAYS[:-1]:
        found = [k for k, r in all_.items() if r[way].found]
        print(f"  {way}: a result for {len(found)};", dict(sorted(Counter(r[way].proposal for r in all_.values()).items())))
        print("    microseconds, all:", spread(late(k, way) for k in all_))
        print("    microseconds to a checked result:", spread(late(k, way) for k in found))
        print("    results within 10, 100, 1000, 10000 microseconds:", *(sum(late(k, way) <= t for k in found) for t in (10, 100, 1000, 10000)))
        if way.startswith("turns") and not way.startswith("turns-0"):
            _, p, budget = way.split("-")
            dive = f"turns-0-{budget}"
            failed = [k for k, r in all_.items() if r[way].origin != "boxes"]
            both = [k for k, r in all_.items() if r[way].found and r[dive].found]
            print(f"    the prefix finds {len(all_) - len(failed)}, and dive follows for {len(failed)}, of which it finds {sum(all_[k][way].found for k in failed)}")
            print("    numbers tried in vain:", spread(all_[k][way].tried for k in failed))
            print("    against dive: gained", names(k for k, r in all_.items() if r[way].found and not r[dive].found),
                  "lost", names(k for k, r in all_.items() if r[dive].found and not r[way].found))
            print(f"    other numbers than dive: {sum(all_[k][way].numbers != all_[k][dive].numbers for k in both)} of {len(both)};",
                  f"the time is less for {sum(late(k, way) < late(k, dive) for k in all_)} of {len(all_)}")
            old = [k for k in found if all_[k]["full"].found]
            print(f"    other numbers than full: {sum(all_[k][way].numbers != all_[k]['full'].numbers for k in old)} of {len(old)}")
            print("    largest number, sums over the requests that both find:", sum(max(all_[k][way].numbers) for k in both), "against",
                  sum(max(all_[k][dive].numbers) for k in both))
    for total in TOTALS:
        fates = {k: (r[f"boxes-{total}"].found, r[f"turns-0-{total}"].found) for k, r in all_.items()}
        print(f"  with {total}: found by both {sum(f == (True, True) for f in fates.values())}; only by boxes", names(k for k, f in fates.items() if f == (True, False)),
              "; only by dive", names(k for k, f in fates.items() if f == (False, True)), "; by neither", names(k for k, f in fates.items() if f == (False, False)))
        found_by = [k for k, f in fates.items() if f[0]]
        print("    numbers tried by the boxes where they find a result:", spread(all_[k][f"boxes-{total}"].tried for k in found_by))
        print("    steps of dive where it finds one:", spread(all_[k][f"turns-0-{total}"].steps for k, f in fates.items() if f[1]))
    none = [k for k, r in all_.items() if not any(x.found for x in r.values())]
    print("  no way finds a result:", names(none), "- microseconds for them:",
          {way: round(sum(late(k, way) for k in none)) for way in ("turns-0-30000", "turns-200-30000", "boxes-30000", "full")})


def main() -> None:
    where = Path(sys.argv[1])
    assert (where / "ways").read_text().split() == WAYS
    groups: dict[str, tuple[dict[Key, dict[str, Run]], dict[Key, dict[str, int]]]] = {}
    for name in (*m40.OLD, "far"):
        all_ = replay(where / f"{name}.replay", m40.requests(where / f"{name}.in"))
        lines = [t.rstrip("\n").split("\t") for t in (where / f"{name}.time").open()]
        times = {(f[0], f[1]): dict(zip(WAYS, map(int, f[2:]), strict=True)) for f in lines}
        assert times.keys() == all_.keys()
        runs, all_times = groups.setdefault("far" if name == "far" else "the sets of step M34", ({}, {}))
        assert not runs.keys() & all_.keys()
        runs |= all_
        all_times |= times
    assert [len(g[0]) for g in groups.values()] == [3106, 800]
    for title, (runs, all_times) in groups.items():
        show(title, runs, all_times)
    print("\n== numbers from outside, which count for no way:")
    for text in (where / "supplied").open():
        name, _, says = text.rstrip("\n").split("\t")
        assert says.startswith("result")
        print(f"  {name}: {says}")


if __name__ == "__main__":
    main()
