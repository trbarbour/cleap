"""Step I40: the tables of doc/reports/REPORT-I40.md. Run `scripts/i40/grouping.py`."""
from __future__ import annotations

import itertools
import math
import statistics
from collections.abc import Sequence
from dataclasses import replace

import landing_path as lp

import grouping as g
from grouping import Case, Grouping

SHORTER: float = 72.0       # what I37 found the build job could save
# I39's replacement of two cases of this file: 68 s before and 7 s after, one run each on a machine that isn't CI's.
REGISTRATION: str = "060-E5-registration"
SHARE: float = 7 / 68


def cases(xs: Sequence[lp.Landing], usual: dict[str, float], same_speed: bool = False) -> list[Case]:
    return [Case.of(x, usual, same_speed) for x in xs]


def row(j: g.Judged) -> list[object]:
    return [f"{j.median:.0f}", f"{j.mean:.1f}", f"{min(j.saved):.0f} to {max(j.saved):.0f}", f"{j.worse:.0%}", f"{j.worst:.0f}"]


HEAD = ["median", "mean", "range", "slower draws", "worst loss"]


def machines_matter(xs: Sequence[lp.Landing], usual: dict[str, float]) -> tuple[float, float]:
    """The correlation of the logs of two tests' times over the usual ones, each test centred on its own mean and each landing
    on its own: for two tests of one job, and of two jobs of one landing. Tests of 20 s and more, since GitHub's clock has
    whole seconds. If a slow machine slows all that it runs, the first is clearly above the second."""
    big = [f for f, t in usual.items() if t >= 20]
    at = [{(s.what): (n, math.log(s.seconds / usual[s.what])) for n, j in x.run.jobs.items() for s in j.segments if s.what in big} for x in xs]
    means = {f: statistics.fmean(t[f][1] for t in at) for f in big}
    same: list[tuple[float, float]] = []
    other: list[tuple[float, float]] = []
    for t in at:
        off = statistics.fmean(v - means[f] for f, (_, v) in t.items())
        z = {f: (n, v - means[f] - off) for f, (n, v) in t.items()}
        for f, h in itertools.combinations(big, 2):
            (same if z[f][0] == z[h][0] else other).extend([(z[f][1], z[h][1]), (z[h][1], z[f][1])])
    return statistics.correlation(*zip(*same)), statistics.correlation(*zip(*other))


def tail(c: Case, parts: Grouping) -> list[float]:
    """From the end of the build to the end of the last self-test, for four groups on machines like the landing's own."""
    alone = replace(c, beside=0.0, behind=0.0)      # the other jobs are left out
    return [alone.length_with(parts.parts(), order) - c.green - c.build
            for order in itertools.product(range(len(c.machines)), repeat=len(g.LABELS))]


def registration(d: g.Data, train: Sequence[Case], later: Sequence[Case], found: Sequence[Grouping]) -> None:
    """I39's shorter test, alone and with groupings chosen for it on the training landings. The control is today's gate."""
    lean = [c for c in later if c.route == "Lean only"]
    print("## With I39's shorter registration test\n")
    for share in (SHARE, 2 * SHARE):
        fast_train, fast_lean = ([g.shorter(c, REGISTRATION, share) for c in xs] for xs in (train, lean))
        usual = {**d.usual, REGISTRATION: d.usual[REGISTRATION] * share}
        fitting = g.candidates(d.control, usual, fast_train)
        store = Grouping("141 moved", {**d.control.group, "141-CB1-store": "c"})
        named = [("alone", d.control), ("141 from b to c", store), ("with the two moves of today", found[1]), *((f"fitting: {x.name}", x) for x in fitting)]
        print(f"The test takes {share:.0%} of its time: {d.usual[REGISTRATION]:.0f} s to {usual[REGISTRATION]:.0f} s; "
              f"on the later landings it took {lp.spread([c.seconds[REGISTRATION] * c.machines[c.stood[REGISTRATION]].speed for c in lean])} s; machine minutes saved "
              f"{statistics.median(c.minutes(d.control) - f.minutes(d.control) for c, f in zip(lean, fast_lean)):.1f}\n")
        lp.table(["Grouping", *g.LABELS, "files moved", *HEAD],
                 [[n, *(f"{sum(usual[f] for f in p):.0f}" for p in x.parts()), ", ".join(f"{f[:3]} {d.control.group[f]}-{x.group[f]}" for f in x.changed(d.control))
                   if len(x.changed(d.control)) < 5 else len(x.changed(d.control)), *row(g.judge(x, d.control, lean, fast_lean))] for n, x in named])
        flat = cases([x for x in d.later if x.route == "Lean only"], d.usual, True)
        mixed = [c for c in later if c.route != "Lean only"]
        for n, x in named[:2]:
            j = g.judge(x, d.control, flat, [g.shorter(c, REGISTRATION, share) for c in flat])
            m = g.judge(x, d.control, mixed, [g.shorter(c, REGISTRATION, share) for c in mixed])
            print(f"- {n}: if no machine were slower, median {j.median:.0f}, mean {j.mean:.1f}; Lean with Agda {m.median:.0f}")
        print()


def main() -> None:
    d = g.data()
    usual = d.usual
    train, later = cases(d.train, usual), cases(d.later, usual)
    lean = [c for c in later if c.route == "Lean only"]
    found = g.candidates(d.control, usual, train)
    print(f"Three groups {len(d.before)}, chosen on {len(train)}, judged on {len(later)}: {len(lean)} Lean only, "
          f"{len(later) - len(lean)} mixed\n")

    print("## The groups: the usual seconds of their tests\n")
    lp.table(["Grouping", *g.LABELS, "files with another first line"],
             [[x.name, *(f"{sum(usual[f] for f in p):.0f}" for p in x.parts()), len(x.changed(d.control))] for x in [d.control, *found]])
    for x in found[:3]:
        print(f"- {x.name}: " + ", ".join(f"{f} {d.control.group[f]} to {x.group[f]}" for f in x.changed(d.control)))
    print("- longest first: " + "; ".join(f"{label}: " + ", ".join(p) for label, p in zip(g.LABELS, found[3].parts())) + "\n")

    print("## Seconds saved\n")
    hindsight = g.descend(found[3], "the best with hindsight", g.cost(later))
    lp.table(["Grouping", "judged on", *HEAD],
             [[x.name, name, *row(g.judge(x, d.control, xs))] for x in found
              for name, xs in (("its training landings", train), ("later landings", later), ("later, Lean only", lean))]
             + [[hindsight.name, "later landings", *row(g.judge(hindsight, d.control, later))]])
    print(f"Checks today, later Lean only landings: recorded {lp.spread([c.recorded for c in lean])}, control {lp.spread([c.expected(d.control) for c in lean])} s; "
          f"machine minutes of the self-tests {statistics.median(c.minutes(d.control) for c in lean):.1f}, "
          f"the same in every grouping: {all(abs(c.minutes(x) - c.minutes(d.control)) < 1e-9 for c in later for x in found)}\n")

    print("## The model\n")
    same, other = machines_matter([*d.train, *d.later], usual)
    print(f"- Correlation of two tests' times on one machine {same:.2f}, on two machines of one landing {other:.2f}")
    old = cases(d.before, g.usual_times(d.before, d.control.group))
    four = [statistics.fmean(tail(c, d.control)) for c in old]
    three, seen = ([max(x.run.ends()[n] for n in x.run.jobs if lp.kind(n) == "self-test") - x.run.ends()["build"] for x in xs]
                   for xs in (d.before, d.train))
    print(f"- From build to last self-test: recorded with three groups {statistics.fmean(three):.0f}; foretold from them for four {statistics.fmean(four):.0f}; "
          f"recorded with four {statistics.fmean(seen):.0f} (means)")
    same_speed = cases([x for x in d.later if x.route == "Lean only"], usual, True)
    flat = [g.judge(x, d.control, same_speed) for x in found]
    print("- If no machine were slower than another, later Lean only: " + "; ".join(f"{j.grouping.name} median {j.median:.0f}, mean {j.mean:.1f}" for j in flat))
    # An older training set: the landings with three groups choose, the later ones judge.
    early_usual = g.usual_times(d.before, d.control.group)
    lpt = g.longest_first(early_usual)
    print("- Longest first, chosen on the landings with three groups: on the 27, " + "; on the later ones, ".join(
        f"median {(j := g.judge(lpt, d.control, xs)).median:.0f}, mean {j.mean:.1f}" for xs in (train, later)))
    rolling: list[float] = []
    everything = [*d.train, *d.later]
    for i in range(5, len(everything)):
        u = g.usual_times(everything[:i], d.control.group)
        rolling.append(g.judge(g.longest_first(u), d.control, [Case.of(everything[i], u)]).mean)
    print(f"- Longest first, chosen again before each landing on all before it ({len(rolling)}): {lp.spread(rolling)}, mean {statistics.fmean(rolling):.1f}\n")

    print("## By the group that ended last\n")
    last = {x.pr: x.run.chain()[-2].name for x in d.later}
    lp.table(["Last job", "landings", *(x.name for x in found)],
             [[n, sum(v == n for v in last.values()), *(f"{g.judge(x, d.control, [c for c in later if last[c.pr] == n]).mean:.1f}" for x in found)]
              for n in sorted(set(last.values()))])

    print("## What if (Lean only, median and mean seconds saved)\n")
    def cell(x: Grouping, xs: Sequence[Case]) -> str:
        j = g.judge(x, d.control, xs)
        return f"{j.median:.0f}, {j.mean:.1f}"
    rows: list[list[object]] = [["as recorded", *(cell(x, lean) for x in found)],
                                [f"a build {SHORTER:.0f} s shorter", *(cell(x, [g.earlier(c, SHORTER) for c in lean]) for x in found)]]
    for label in g.LABELS:
        def grown(x: Grouping, label: str = label) -> str:
            new = "999-new"
            js = [(c.expected(Grouping("", {**d.control.group, new: label})), c.expected(Grouping("", {**x.group, new: label})))
                  for c in (g.longer(c, new, 30) for c in lean)]
            saved = [a - b for a, b in js]
            return f"{statistics.median(saved):.0f}, {statistics.fmean(saved):.1f}"
        rows.append([f"a new test of 30 s in group {label}", *(grown(x) for x in found)])
    for f in sorted(usual, key=lambda f: -usual[f])[:10]:
        rows.append([f"{f} takes 30 s more", *(cell(x, [g.longer(c, f, 30) for c in lean]) for x in found)])
    lp.table(["Change", *(x.name for x in found)], rows)

    registration(d, train, later, found)

    print("## How the tests grow: median seconds\n")
    u3, u4 = g.usual_times(d.before, usual), g.usual_times(d.later, usual)
    lp.table(["Test", "group", f"24 December, three groups ({len(d.before)})", f"the {len(train)}", f"later ({len(later)})"],
             [[f, d.control.group[f], f"{u3[f]:.0f}", f"{usual[f]:.0f}", f"{u4[f]:.0f}"] for f in sorted(usual, key=lambda f: (-usual[f], f)) if usual[f] >= 4])
