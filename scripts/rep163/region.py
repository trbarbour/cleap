#!/usr/bin/env python3
"""Step REP163: how far a list of tails for seven fields can be changed without getting shorter.

    python3 scripts/rep163/region.py weights LIST ROUNDS OUT     find weights for a list (scipy, highspy)
    python3 scripts/rep163/region.py spread LIST OUT             other weights: no tail should lack much
    python3 scripts/rep163/region.py check LIST WEIGHTS          what the weights show, in whole numbers only
    python3 scripts/rep163/region.py search LIST WEIGHTS SIZE SECONDS     the shortest completion in a region (ortools)
    python3 scripts/rep163/region.py differ LIST OTHER SECONDS    the same, where the list differs from another one
    python3 scripts/rep163/region.py bound LIST WEIGHTS SIZE      weights for a region of `search` alone
    python3 scripts/rep163/region.py bound LIST OTHER             weights for a region of `differ` alone
    python3 scripts/rep163/region.py lean LIST WEIGHTS SPREAD     write the certificates as Lean modules

A demand is a field and a tail without it. A list must serve every demand. Give each demand that only one tail of the list serves a
weight. The *load* of a tail is the sum of the weights of its seven demands. Let no load be more than `CAP`. Another list that serves
all demands leaves out some tails of this one and has some new ones. Then the new ones carry the load of those left out. So a shorter
list leaves out tails that lack `CAP` or more together. `check` finds a *region*: tails that lack less than that together. If the others
stay, no list is shorter.

The plan for the searches, fixed before the first of them: the four lists of step REP153 (two with 1,988 tails, two with 1,994), and for
each the regions with 200, 400 and 600 tails. A region begins with the tails that must stay in `check`, since a shorter list has to leave
out one of them. Then the tails follow that are nearest: those whose demands the most promising new tails need. Each search has 300 s
and four threads. It ends with the shortest completion, or with a bound and the statement that it isn't finished.

A second plan, fixed after the regions with 200 and 400 tails, which took six seconds at most, and before the first run of its own.
Six more searches with the same limits. `differ` for the first list against each of the other three, and for the first control against
the second. Its region has the tails that aren't in the other list, and those that serve a demand that is served more than once. And
`search` for the first list with 800 and 1,000 tails.

The weights are a solution of a linear program: the tails should lack little. In each round a tail that lacked much counts for less,
so that a few tails lack much and the others nothing. Nothing relies on the program, since `check` and Lean only add and compare.
"""
import re
import sys
import time
from collections import Counter
from itertools import permutations
from pathlib import Path

CAP = 0xFFFF
FIELDS = "1234567"
TAILS = ["".join(t) for n in range(8) for t in permutations(FIELDS, n)]
INDEX = {w: i for i, w in enumerate(TAILS)}
EMPTY = INDEX[""]
DEMANDS = {}
ASKS = [[DEMANDS.setdefault((m, w.replace(m, "")), len(DEMANDS)) for m in FIELDS] for w in TAILS]
SERVERS = [[] for _ in DEMANDS]
for _w, _a in enumerate(ASKS):
    for _d in _a:
        SERVERS[_d].append(_w)


def read(file):
    """A list that serves all demands. The empty tail must be there too, although others can serve its demands."""
    tails = [INDEX["" if w == "0" else w] for w in Path(file).read_text().split()]
    assert EMPTY in tails and len(set(tails)) == len(tails) and {d for w in tails for d in ASKS[w]} == set(range(len(DEMANDS)))
    return tails


def alone(tails):
    """The demands that one tail serves."""
    count = Counter(d for w in tails for d in ASKS[w])
    return [d for d in count if count[d] == 1]


def solve(rows, lower, upper, cost, seconds):
    import highspy
    import numpy as np
    h = highspy.Highs()
    for option, value in {"output_flag": False, "time_limit": float(seconds), "solver": "ipm", "run_crossover": "off"}.items():
        h.setOptionValue(option, value)
    p = highspy.HighsLp()
    p.num_col_, p.num_row_ = len(cost), len(rows)
    p.col_cost_, p.col_lower_, p.col_upper_ = np.array(cost), np.zeros(len(cost)), np.full(len(cost), np.inf)
    p.row_lower_, p.row_upper_ = np.array(lower), np.array(upper)
    starts = [0]
    for r in rows:
        starts.append(starts[-1] + len(r))
    p.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    p.a_matrix_.start_, p.a_matrix_.index_ = np.array(starts), np.array([i for r in rows for i in r])
    p.a_matrix_.value_ = np.ones(starts[-1])
    h.passModel(p)
    h.run()
    assert h.getModelStatus() == highspy.HighsModelStatus.kOptimal, h.getModelStatus()
    return list(h.getSolution().col_value)


def whole(place, x):
    """Whole weights from a solution. They are rounded down."""
    found = [0] * len(DEMANDS)
    for d, i in place.items():
        found[d] = max(0, int(CAP * 0.99999 * x[i]))
    return found


def spread(file, out):
    """The variables are the weights of the demands, and the most that a tail of the list lacks."""
    tails = set(read(file))
    place = {d: i for i, d in enumerate(alone(tails))}
    rows, lower, upper = [], [], []
    for w in range(len(TAILS)):
        r = [place[d] for d in ASKS[w] if d in place]
        rows.append(r), lower.append(-float("inf")), upper.append(1.0)
        if w in tails:
            rows.append(r + [len(place)]), lower.append(1.0), upper.append(float("inf"))
    found = whole(place, solve(rows, lower, upper, [0.0] * len(place) + [1.0], 1800))
    Path(out).write_text(" ".join(map(str, found)) + "\n")


def weights(file, rounds, out):
    """The variables are the weights of the demands, and what each tail of the list lacks."""
    tails = read(file)
    place = {d: i for i, d in enumerate(alone(tails))}
    lack = {w: len(place) + i for i, w in enumerate(tails)}
    rows, lower, upper = [], [], []
    for w in range(len(TAILS)):
        r = [place[d] for d in ASKS[w] if d in place]
        if w in lack:
            rows.append(r + [lack[w]]), lower.append(1.0), upper.append(1.0)
        elif r:
            rows.append(r), lower.append(-float("inf")), upper.append(1.0)
    cost, best = [1.0] * len(tails), None
    for k in range(rounds):
        begin = time.time()
        x = solve(rows, lower, upper, [0.0] * len(place) + cost, 1800)
        found = whole(place, x)
        n = region(tails, found)[1]
        missing = x[len(place):]
        print(f"round {k}: together they lack {sum(missing):.3f}, {len(n)} tails stay, {time.time() - begin:.0f} s", flush=True)
        if best is None or len(n) < best:
            best = len(n)
            Path(out).write_text(" ".join(map(str, found)) + "\n")
        cost = [1 / (m + 0.01) for m in missing]
        top = max(cost)
        cost = [c / top for c in cost]


def region(tails, found):
    """The tails of the region, and those that stay. All numbers are whole."""
    once = set(alone(tails))
    assert all(y == 0 or d in once for d, y in enumerate(found))
    load = [sum(found[d] for d in a) for a in ASKS]
    assert max(load) <= CAP
    left, free = CAP - 1, []
    for w in sorted(tails, key=lambda w: (CAP - load[w], w)):
        left -= max(0, CAP - load[w])
        if left < 0:
            break
        free.append(w)
    return free, [w for w in tails if w not in set(free)]


def search(file, weighted, size, seconds):
    """The shortest completion, if all tails stay but those outside of the weights' region and the ones nearest to them."""
    complete(file, read(file), nearest(file, weighted, size), seconds)


def nearest(file, weighted, size):
    tails = read(file)
    free = set(region(tails, list(map(int, Path(weighted).read_text().split())))[1])
    here = set(tails)
    while len(free) < size:
        kept = {d for w in tails if w not in free for d in ASKS[w]}
        gain = [sum(d not in kept for d in a) for a in ASKS]
        rank = {w: sum(max(0, gain[v] - 4) for d in ASKS[w] for v in SERVERS[d] if v not in here) for w in tails if w not in free}
        free |= set(sorted(rank, key=lambda w: (-rank[w], w))[:min(25, size - len(free))])
    return free


def differ(file, other, seconds):
    print("against", Path(other).name, end=": ")
    complete(file, read(file), apart(file, other), seconds)


def apart(file, other):
    """The region: what isn't in the other list, and what serves a demand that is served more than once."""
    tails, there = read(file), set(read(other))
    once = set(alone(tails))
    return {w for w in tails if w not in there or any(d not in once for d in ASKS[w])}


def bound(file, free):
    """Weights for the demands of a region alone: how many tails do they need at least? The answer is checked in whole numbers."""
    kept = {d for w in read(file) if w not in free for d in ASKS[w]}
    place = {d: i for i, d in enumerate(d for d in range(len(DEMANDS)) if d not in kept)}
    rows = [r for a in ASKS if (r := [place[d] for d in a if d in place])]
    found = whole(place, solve(rows, [-float("inf")] * len(rows), [1.0] * len(rows), [-1.0] * len(place), 600))
    assert max(sum(found[d] for d in a) for a in ASKS) <= CAP and all(found[d] == 0 for d in kept)
    least = -(-sum(found) // CAP)
    print(f"{Path(file).name}: region {len(free)}, {len(place)} demands need {least} tails or more ({sum(found) / CAP:.3f})", flush=True)


def complete(file, tails, free, seconds):
    """The shortest completion, if the tails that aren't in `free` stay."""
    from ortools.sat.python import cp_model
    kept = {d for w in tails if w not in free for d in ASKS[w]}
    open_ = [d for d in range(len(DEMANDS)) if d not in kept]
    m = cp_model.CpModel()
    x = {w: m.new_bool_var(TAILS[w]) for w in sorted({w for d in open_ for w in SERVERS[d]} | (free & {EMPTY}))}
    if EMPTY in free:
        m.add(x[EMPTY] == 1)
    for d in open_:
        m.add_bool_or([x[w] for w in SERVERS[d]])
    m.minimize(sum(x.values()))
    for w in x:
        m.add_hint(x[w], w in free)
    s = cp_model.CpSolver()
    s.parameters.num_workers, s.parameters.max_time_in_seconds, s.parameters.random_seed = 4, seconds, 1
    status = s.solve(m)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        print(f"{Path(file).name}: region {len(free)}, no completion found, bound {s.best_objective_bound:.0f}, {s.status_name(status)}")
        return
    new = [w for w in x if s.value(x[w])]
    print(f"{Path(file).name}: region {len(free)}, {len(open_)} demands, {len(x)} tails for them; shortest {len(new)}, "
          f"bound {s.best_objective_bound:.0f}, {s.status_name(status)}, {s.wall_time:.0f} s", flush=True)
    result = [w for w in tails if w not in free] + new
    assert EMPTY in result and {d for w in result for d in ASKS[w]} == set(range(len(DEMANDS)))
    if len(new) < len(free):
        print("shorter:", len(result), " ".join(TAILS[w] or "0" for w in result))


def check(file, weighted):
    tails, found = read(file), list(map(int, Path(weighted).read_text().split()))
    free, stay = region(tails, found)
    lack = [CAP - sum(found[d] for d in ASKS[w]) for w in tails]
    print(f"{Path(file).name}: {len(tails)} tails, region {len(free)}, {len(stay)} stay; a shorter list leaves out "
          f"{-(-CAP // max(lack))} tails or more")
    print("  the tails that stay, by length:", dict(sorted(Counter(len(TAILS[w]) for w in stay).items())))


def numbers(items, digits, per):
    lines = ["0x1" + "".join(format(v, "0%dx" % digits) for v in items[i:i + per]) for i in range(0, len(items), per)]
    return "[\n  " + ",\n  ".join(lines) + "]"


def words(w=""):
    """All tails in the order of their numbers in Lean."""
    yield w
    for x in FIELDS:
        if x not in w:
            yield from words(w + x)


def module(name, before, about, body):
    """One of the four modules. The kernel keeps what it has evaluated until a module ends, so each has only a part of the work."""
    space = name.removesuffix("Tails")
    Path(f"Cleap/Tests/REP163{name}.lean").write_text(f"""import Cleap.Tests.REP163{before}

/-!
# Cleap.Tests.REP163{name}: {about} (step REP163)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP163.md. From `scripts/rep163/region.py`; nothing relies on how the weights
were found.
-/

namespace Cleap.Tests.REP163.{space}

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse
open REP142Best (tails)

set_option Elab.async false
set_option maxRecDepth 100000

{body}
end Cleap.Tests.REP163.{space}
""")


def pair(name, before, about, found, tails, extra):
    listed = [0 if not w else found[DEMANDS[w[0], w[1:]]] for w in words()]
    module(name, before, about, f"""/-- The weights. -/
def weights : List Nat := read 16 {numbers(listed, 4, 30)}

theorem done : bounded cap 7 fields (places (trie weights) fields []) = true := by decide +kernel
""")
    shares = [sum(found[i] for (m, _), i in DEMANDS.items() if m == x) for x in FIELDS]
    assert sum(found[d] for w in tails for d in ASKS[w]) <= sum(shares)
    module(name + "Tails", name, "what these weights give for the list of step REP142", "\n".join(
        f"theorem share{x} : Nat.ble {n} (share (trie weights) {i}) = true := by decide +kernel" for i, (x, n) in enumerate(zip(FIELDS, shares)))
        + f"""

/-- All weights. -/
theorem enough : {sum(shares)} ≤ total (weight (trie weights)) fields := shares {" ".join(f"share{x}" for x in FIELDS)}

theorem all : sum (load (weight (trie weights)) fields) (plain tails) ≤ {sum(shares)} := Nat.le_of_ble_eq_true (by decide +kernel)

{extra}""")


def lean(file, weighted, spreaded):
    tails, found, wide = read(file), *(list(map(int, Path(f).read_text().split())) for f in (weighted, spreaded))
    stay = [TAILS[w] for w in region(tails, found)[1]]
    lines = ["0".join(stay[i:i + 14]) for i in range(0, len(stay), 14)]
    pair("Stay", "Data", "weights that show which tails a shorter list must leave out", found, tails, f"""/-- The tails that stay. -/
def stay : List (List (Fin 7)) := [
  {(","+chr(10)+"  ").join(lines)}].flatMap REP63Seven.line

theorem few : cap * tails.length < {sum(found)} + (cap + sum (fun w => cap - load (weight (trie weights)) fields w) (plain stay)) :=
  Nat.le_of_ble_eq_true (by decide +kernel)
""")
    lack = max(CAP - sum(wide[d] for d in ASKS[w]) for w in tails)
    pair("Far", "StayTails", "weights that show how many tails a shorter list must leave out", wide, tails, f"""/-- The most that a tail of the list lacks. -/
def most : Nat := {lack}

theorem each : ((plain tails).all fun w => Nat.ble (cap - load (weight (trie weights)) fields w) most) = true := by decide +kernel
""")
    print(len(stay), "tails stay; the most that one lacks:", lack, "of", CAP)


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    command, *args = sys.argv[1:]
    if command == "weights":
        weights(args[0], int(args[1]), args[2])
    elif command == "spread":
        spread(*args)
    elif command == "check":
        check(*args)
    elif command == "lean":
        lean(*args)
    elif command == "differ":
        differ(args[0], args[1], float(args[2]))
    elif command == "bound":
        bound(args[0], nearest(args[0], args[1], int(args[2])) if len(args) == 3 else apart(args[0], args[1]))
    elif command == "search":
        search(args[0], args[1], int(args[2]), float(args[3]))
