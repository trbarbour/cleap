#!/usr/bin/env python3
"""Step REP187: can the 558 cases of step REP176 share one checked vector of weights?

    python3 scripts/rep187/share.py known LIST OTHER             the four cases that Lean has
    python3 scripts/rep187/share.py held LIST OTHER CASES        one deep case, not looked at before
    python3 scripts/rep187/share.py lean LIST OTHER CASES        writes the Lean modules

LIST, OTHER and CASES are those of scripts/rep176/cross.py. The 929 tails outside of the region stay in every case.

The idea. One vector of weights y is checked once, over all tails: no load is more than CAP. A case changes some weights: `up` or `down`.
Only a tail that serves a demand with a larger weight can get too heavy, and a demand has eight servers at most. So a case checks only
these tails. A tail that the case has lacks CAP minus its load, and this counts; it need not carry nothing. A tail that the case leaves
out may carry more than CAP. So
    CAP * tails >= all weights + the lacks of the tails that are there.

The plan, committed before the first run.
Baseline: each case has all 13,700 weights, 60 KB of source, 43 s and 6.1 GB in the kernel; 558 cases are 6.7 hours.
1. `known`, for the four cases of 1,055: y is the solution of the program for the region without a case. The changes are those with the
   least sum of increases, by a second program. This is for trials: the method may be changed after it, and each change is reported.
2. `held`, once, when the method is fixed: the case with the most tails named in CASES, and the lowest value among those, with its own
   bound of 1,059. No other case of CASES is tried before.
3. Lean: the common vector, the known cases and the held-out one, with a corrupted weight and a case left out as controls. Then the
   estimate for all 558, from the held-out case and from the sizes that the script finds. No full replay.
Success: the held-out case takes a fifth of 43 s or less, and a fifth of the source. Budget: two hours of the programs.
If the changes of a case are larger than that, this is the result, with the size.

The first trial. Changes of one common vector are too many. The four known cases need 940 to 1,924 increases, and 5,315 to 8,440 of the
13,700 tails have to be looked at, for a gain of less than one tail. Asking again with a price for each change that is used (four rounds)
brought the case with 940 down to 532, with 3,166 tails: more than a fifth. A deep case has to gain five tails.

The second plan, committed before its first run: share the walk, not the weights. All cases ask the same 13,700 x 7 demands, and the
kernel's time goes into finding them, not into adding. So each demand gets one large number with a lane of 48 bits for each case, and one
walk checks all cases. A lane has a weight of 16 bits, so a load is allowed if its number has no bit outside of a mask: 16 ones in a lane,
none for a tail that the case has, 48 for one that it leaves out.
2. `held`, once: the case as above, with its weights from the program of step REP176.
3. Lean: one module with five lanes, the four known cases and the held-out one. Controls: a corrupted weight in one lane, and a case left out.
   Then the time and memory of the same walk with 558 lanes, the five of them repeated, to estimate the full replay. Its source is counted,
   not written. Success: as above, for each case.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/rep176"))
sys.path.insert(0, str(ROOT / "scripts/rep163"))
from cross import Region, program  # noqa: E402
from region import ASKS, DEMANDS, EMPTY, INDEX, SERVERS, TAILS  # noqa: E402

CAP = 0xFFFF
KNOWN = [((), ("53126", "427653", "5423")), (("5423",), ("53126", "427653")), (("427653",), ("53126",)), (("53126",), ())]


def solve(cost, lower, upper, rows, low, high):
    """The least cost, by an interior point method. Rows are lists of pairs."""
    import highspy
    import numpy as np
    h = highspy.Highs()
    for option, value in {"output_flag": False, "time_limit": 300.0, "solver": "ipm", "run_crossover": "on"}.items():
        h.setOptionValue(option, value)
    p = highspy.HighsLp()
    p.num_col_, p.num_row_ = len(cost), len(rows)
    p.col_cost_, p.col_lower_, p.col_upper_ = np.array(cost, float), np.array(lower, float), np.array(upper, float)
    p.row_lower_, p.row_upper_ = np.array(low, float), np.array(high, float)
    p.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    p.a_matrix_.start_ = np.cumsum([0] + [len(r) for r in rows])
    p.a_matrix_.index_ = np.array([j for r in rows for j, _ in r])
    p.a_matrix_.value_ = np.array([a for r in rows for _, a in r], float)
    h.passModel(p)
    h.run()
    if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        return None
    return list(h.getSolution().col_value)


def common(r, omit=(), stay=()):
    """Whole weights for the region, for each demand."""
    _, _, _, y, _ = r.bound(omit=omit, stay=stay)
    out = [0] * len(DEMANDS)
    for d, v in y.items():
        out[d] = v * CAP >> 30
    return out


def changes(r, base, omit, stay, least, margin=0.02):
    """Few changes of `base` that show `least` tails in the region, in whole numbers: a dictionary from demands to new weights."""
    open_ = r.open
    n = len(open_)
    col = {d: i for i, d in enumerate(open_)}
    inf = float("inf")
    load = {w: sum(base[d] for d in ASKS[w]) for w in {w for d in open_ for w in SERVERS[d]}}
    rows, high, low = [], [], []
    out, there = set(omit), set(stay)
    for w in sorted(load):
        if w in out or w in there:
            continue
        s = [col[d] for d in ASKS[w] if d in col]
        rows.append([(j, 1) for j in s] + [(n + j, -1) for j in s])
        low.append(-inf), high.append((CAP - load[w]) / CAP)
    # all weights, and what the tails that are there lack
    gain = [1 - sum(d in ASKS[w] for w in there) for d in open_]
    have = sum(base[d] * g for d, g in zip(open_, gain)) / CAP + len(there)
    rows.append([(j, g) for j, g in enumerate(gain) if g] + [(n + j, -g) for j, g in enumerate(gain) if g])
    low.append(least - 1 + margin - have), high.append(inf)
    x = solve([1] * n + [0.01] * n, [0] * 2 * n, [inf] * n + [base[d] / CAP for d in open_], rows, low, high)
    if x is None:
        return None
    new = {}
    for j, d in enumerate(open_):
        v = x[j] - x[n + j]
        if v > 1.5 / CAP:
            new[d] = base[d] + int(v * CAP)
        elif v < -0.5 / CAP:
            new[d] = max(0, base[d] - int(-v * CAP + 0.999))
    return repaired(base, new, omit, stay)


def repaired(base, new, omit, stay):
    """Whole numbers may be too large by a little: take that away."""
    out = set(omit) | set(stay)
    for w in {w for d, v in new.items() if v > base[d] for w in SERVERS[d]} - out:
        over = sum(new.get(d, base[d]) for d in ASKS[w]) - CAP
        for d in ASKS[w]:
            if over > 0 and new.get(d, 0) > base[d]:
                cut = min(over, new[d] - base[d])
                new[d] -= cut
                over -= cut
        assert over <= 0
    return {d: v for d, v in new.items() if v != base[d]}


def check(r, base, new, omit, stay):
    """The bound for the region, in whole numbers, from the changes. The answer: caps, and the tails that have to be looked at."""
    at = lambda d: new.get(d, base[d])  # noqa: E731
    up = {d for d, v in new.items() if v > base[d]}
    touched = {w for d in up for w in SERVERS[d]}
    assert not r.kept & set(new) and not touched & (set(r.tails) - r.free)
    assert all(sum(at(d) for d in ASKS[w]) <= CAP for w in touched - set(omit) - set(stay))
    assert all(sum(base[d] for d in ASKS[w]) <= CAP for w in range(len(TAILS)))
    total = sum(base) + sum(v - base[d] for d, v in new.items())
    lacks = sum(CAP - sum(at(d) for d in ASKS[w]) for w in stay)
    return (total + lacks) / CAP, len(up), len(new) - len(up), len(touched)


def report(r, base, omit, stay, least):
    new = changes(r, base, omit, stay, least)
    if new is None:
        print(f"    no changes show {least}")
        return None
    value, up, down, touched = check(r, base, new, omit, stay)
    print(f"    {value:.3f} for {least}: {up} up, {down} down, {touched} tails to look at", flush=True)
    return new


def known(r):
    base = common(r)
    print(f"common vector: {sum(base) / CAP:.3f}, {sum(v > 0 for v in base)} weights")
    for omit, stay in KNOWN:
        print("  there", " ".join(stay), "missing", " ".join(omit))
        report(r, base, [INDEX[w] for w in omit], [INDEX[w] for w in stay], 1055)


if __name__ == "__main__":
    known(Region(*sys.argv[2:4])) if sys.argv[1] == "known" else None
