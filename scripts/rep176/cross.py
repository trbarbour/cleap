#!/usr/bin/env python3
"""Step REP176: can the region of step REP163 where two lists disagree have a shorter completion?

    python3 scripts/rep176/cross.py region LIST OTHER              the region, what stays, and the protected tails in it
    python3 scripts/rep176/cross.py plain LIST OTHER               lower bounds without branching
    python3 scripts/rep176/cross.py branch LIST OTHER              one bound for each protected tail that is left out first
    python3 scripts/rep176/cross.py deep LIST OTHER SECONDS OUT    the cases that are open after `branch`, split further
    python3 scripts/rep176/cross.py finish LIST OTHER SECONDS IN OUT   goes on with the cases of `deep`, faster
    python3 scripts/rep176/cross.py verify LIST OTHER TREE         solves all closed cases again, and checks that there are no others
    python3 scripts/rep176/cross.py cases LIST OTHER LEAST OUT     few cases that show a bound, for Lean
    python3 scripts/rep176/cross.py lean LIST OTHER LEAST CASES    write the cases as Lean modules
    python3 scripts/rep176/cross.py cuts LIST OTHER SECONDS OUT    bounds with odd sets of demands
    python3 scripts/rep176/cross.py walk LIST OTHER SECONDS SEED   exact searches in parts of the region, with equal exchanges
    python3 scripts/rep176/cross.py forced LIST OTHER SECONDS SIZE  each protected tail left out in turn, and the shortest repair near it
    python3 scripts/rep176/cross.py whole LIST OTHER SECONDS       one exact search with all conditions

LIST is step REP142's list with 1,988 tails, OTHER the first control of step REP153 with 1,994. The *region* is that of step REP163's
`differ`: the tails of LIST that aren't in OTHER, and those that serve a demand that is served more than once. All others stay. A
*completion* serves the demands that those which stay leave open. LIST gives one with as many tails as the region.

Step REP163 proves that a shorter list leaves out 14 tails of LIST or more, and at least one of 56 *protected* ones. Those which stay
are not left out. So a shorter completion leaves out 14 tails of the region, and a protected one in it.

All bounds come from linear programs, rounded, and then checked in whole numbers: each demand has a weight, and no tail may carry more
than `CAP`. The conditions on what is left out are rows of the program too, with weights that count against the bound.

The plan, committed before the first run on this region, after trials on the region against the second control only. Baseline: 1,059 tails, bound 1,054.

1. `region`, once. If there is no protected tail in it, nothing shorter exists, and that is the result.
2. `plain`, once: the bound as before, with 14 left out, with a protected one left out, and with both.
3. `branch`, once. First the bound for each protected tail left out alone. Then these cases, which don't overlap: a protected tail is
   left out, and those before it stay. The order is by the first bound, the highest first, so that the weakest cases have most that stays.
   The smallest bound of all cases holds for every shorter completion. 600 s for each program, two hours together.
4. `cuts`, once, one hour. If S is a set of demands with an odd number, then the tails that serve two of S count one, those that serve
   three or four count two, and so on, and together they count (|S| + 1) / 2 or more. In each round the shortest odd cycle through each
   tail gives candidates, and the 1,500 most violated ones are added. It ends early when a round adds less than 0.005.
5. `forced`, once: for each protected tail, 300 tails near it are free and it is left out. 30 s and four threads for each. The answer is
   how many tails the shortest repair has more than LIST, or a bound.
6. `walk`, four runs of 20 minutes with the seeds 1 to 4, one thread each. Each step frees 80 tails that are near each other, and
   searches for the shortest completion, 20 s at most. If it has as many tails, random prices choose a different one, 3 s at most.
7. `whole`, once, 30 minutes with four threads.

A second plan, after steps 1 to 3 and before the first run of its own. Step 3 gave 1,055, and settled 34 of 56 cases: there every
completion has 1,059 tails or more. `deep` splits the other 22, once, three hours, three processes. A case with a bound under 1,059 is
split by one tail that is left out, or else is there. Six tails are tried, whose value in the solution is nearest to a half: four
protected ones, if there are any, and two others. The split counts whose smaller gain is largest. The case with the lowest bound is
always next. `OUT` gets all cases, so that others can check them. If no case is left, LIST can't be shortened in the region.

A third plan, after 6,000 s of `deep`, whose bound was 1,058 then, and before the first run of its own. If cases are open at the end,
`finish` goes on with them, once, four hours, four processes. It tries three tails for each split, two of them protected, and keeps the
solutions. All else is as in `deep`. If no case is left, `verify` solves each closed case again and checks the tree. `whole` is run
only if cases are left.

The first run of step 4 is void: its cycles went from demand to demand, and always found three demands of one tail. A test with halves
showed this. They go from tail to tail now, and the step is repeated.

Success is a completion with 1,058 tails, which is checked against all demands, or a bound of 1,055 or more. A search that ends by its
time says so and proves nothing.
"""
import random
import re
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/rep163"))
from region import ASKS, DEMANDS, EMPTY, INDEX, SERVERS, TAILS, apart, numbers, read, words  # noqa: E402

CAP = 1 << 30
OUT = 14


def protected():
    """The 56 tails of `Cleap/Tests/REP163StayTails.lean`."""
    text = (ROOT / "Cleap/Tests/REP163StayTails.lean").read_text()
    found = re.search(r"def stay : List \(List \(Fin 7\)\) := \[(.*?)\]\.flatMap", text, re.S)[1]
    tails = [INDEX[w] for line in found.split(",") for w in line.strip().split("0")]
    assert len(set(tails)) == len(tails) == 56
    return tails


class Region:
    def __init__(self, file, other):
        self.tails = read(file)
        self.free = apart(file, other)
        self.kept = {d for w in self.tails if w not in self.free for d in ASKS[w]}
        self.open = [d for d in range(len(DEMANDS)) if d not in self.kept]
        self.guard = [w for w in protected() if w in self.free]
        assert all(w in set(self.tails) for w in protected())

    def bound(self, omit=(), stay=(), out=False, guard=False, cuts=(), seconds=600.0, start=None):
        """The least number of tails, by a linear program. The answer: the checked bound, the solution and the weights."""
        stay = set(stay)
        assert not stay & set(omit)
        done = {d for w in stay for d in ASKS[w]}
        demands = [d for d in self.open if d not in done]
        place = {d: i for i, d in enumerate(demands)}
        use = [w for w in sorted({w for d in demands for w in SERVERS[d]} | (self.free & {EMPTY})) if w not in set(omit)]
        col = {w: j for j, w in enumerate(use)}
        rows = [[(col[w], 1) for w in SERVERS[d] if w in col] for d in demands]
        lower = [1] * len(demands)
        signs = [1] * len(demands)
        if EMPTY in self.free and EMPTY not in stay:
            rows.append([(col[EMPTY], 1)]), lower.append(1), signs.append(1)
        for s in cuts:
            s = frozenset(s) - done
            assert len(s) % 2 == 1
            touch = {w for d in s for w in SERVERS[d] if w in col}
            rows.append([(col[w], (len(s & set(ASKS[w])) + 1) // 2) for w in sorted(touch)])
            lower.append((len(s) + 1) // 2), signs.append(1)
        if out:
            rest = [w for w in self.free if w not in stay and w not in set(omit)]
            rows.append([(col[w], -1) for w in rest if w in col])
            lower.append(OUT - len(set(omit) & self.free) - len(rest)), signs.append(-1)
        if guard:
            rest = [w for w in self.guard if w not in stay and w not in set(omit)]
            rows.append([(col[w], -1) for w in rest if w in col])
            lower.append(1 - len(set(omit) & set(self.guard)) - len(rest)), signs.append(-1)
        x, y = program(rows, lower, len(use), seconds)
        # The rest is in whole numbers. Weights of rows that count against the bound are rounded up.
        weight = [max(0, int(CAP * 0.9999999 * v)) if s > 0 else max(0, int(CAP * v) + 1) for v, s in zip(y, signs)]
        load = [0] * len(use)
        for r, v in zip(rows, weight):
            for j, a in r:
                load[j] += a * v
        top = max(load)
        if top > CAP:
            weight = [v * CAP // top if s > 0 else -(-v * CAP // top) for v, s in zip(weight, signs)]
            load = [0] * len(use)
            for r, v in zip(rows, weight):
                for j, a in r:
                    load[j] += a * v
        assert max(load) <= CAP and min(weight) >= 0
        total = sum(v * b for v, b in zip(weight, lower)) + len(stay) * CAP
        return total / CAP, -(-total // CAP), dict(zip(use, x)), dict(zip(demands, weight)), weight[len(demands):]


def program(rows, lower, columns, seconds):
    import highspy
    import numpy as np
    h = highspy.Highs()
    for option, value in {"output_flag": False, "time_limit": float(seconds), "solver": "ipm", "run_crossover": "off"}.items():
        h.setOptionValue(option, value)
    p = highspy.HighsLp()
    p.num_col_, p.num_row_ = columns, len(rows)
    p.col_cost_, p.col_lower_, p.col_upper_ = np.ones(columns), np.zeros(columns), np.full(columns, np.inf)
    p.row_lower_, p.row_upper_ = np.array(lower, float), np.full(len(rows), np.inf)
    p.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    p.a_matrix_.start_ = np.cumsum([0] + [len(r) for r in rows])
    p.a_matrix_.index_ = np.array([j for r in rows for j, _ in r])
    p.a_matrix_.value_ = np.array([a for r in rows for _, a in r], float)
    h.passModel(p)
    h.run()
    assert h.getModelStatus() == highspy.HighsModelStatus.kOptimal, h.getModelStatus()
    s = h.getSolution()
    return list(s.col_value), list(s.row_dual)


def region(r):
    left = {w for w in r.tails if w not in r.free}
    print(f"list {len(r.tails)}, region {len(r.free)}, {len(left)} stay, {len(r.open)} open demands, "
          f"{len({w for d in r.open for w in SERVERS[d]})} tails for them; {len(r.guard)} of the 56 protected tails are in the region")
    print("  protected:", " ".join(TAILS[w] or "0" for w in r.guard))


def plain(r):
    for name, rows in {"as before": {}, "14 left out": {"out": True}, "a protected one left out": {"guard": True},
                       "both": {"out": True, "guard": True}}.items():
        begin = time.time()
        value, least, x, _, _ = r.bound(**rows)
        gone = sum(1 - x.get(w, 0.0) for w in r.free)
        print(f"{name}: {value:.3f}, so {least}; the solution leaves out {gone:.1f}, of the protected ones "
              f"{sum(1 - x.get(w, 0.0) for w in r.guard):.2f}; {time.time() - begin:.0f} s", flush=True)


def branch(r):
    begin, alone = time.time(), {}
    for w in r.guard:
        alone[w] = r.bound(omit=[w], out=True)[0]
        print(f"without {TAILS[w] or '0'}: {alone[w]:.3f}, {time.time() - begin:.0f} s", flush=True)
    order, least = sorted(r.guard, key=lambda w: (-alone[w], w)), []
    for i, w in enumerate(order):
        if time.time() - begin > 7200:
            print(f"out of time: {len(order) - i} cases have no bound of their own")
            least += [alone[v] for v in order[i:]]
            break
        value = r.bound(omit=[w], stay=order[:i], out=True)[0]
        least.append(value)
        print(f"case {i + 1}, without {TAILS[w] or '0'}: {value:.3f}, {time.time() - begin:.0f} s", flush=True)
    print(f"all cases: {min(least):.3f} or more")


def split(task):
    """A case, split by the best of some tails: that tail, and the bound without it and with it."""
    omit, stay = task
    _, _, x, _, _ = HERE.bound(omit=omit, stay=stay, out=True)
    known, half = set(omit) | set(stay), {w: abs(v - 0.5) for w, v in x.items() if 0.02 < v < 0.98}
    order = sorted((w for w in half if w not in known), key=lambda w: (half[w], w))
    guard = [w for w in order if w in HERE.guard][:4]
    best = None
    for w in guard + [w for w in order if w not in guard][:6 - len(guard)]:
        a, b = HERE.bound(omit=omit + [w], stay=stay, out=True)[:2], HERE.bound(omit=omit, stay=stay + [w], out=True)[:2]
        score = (min(a[0], b[0], GOAL), a[0] + b[0])
        if best is None or score > best[0]:
            best = score, w, a, b
    return task, best


HERE, GOAL = None, 1059


def deep(r, seconds, out):
    import heapq
    import json
    from multiprocessing import Pool
    global HERE
    HERE = r
    assert len(r.free) == GOAL
    begin, tree, heap = time.time(), [], []
    alone = {w: r.bound(omit=[w], out=True)[0] for w in r.guard}
    order = sorted(r.guard, key=lambda w: (-alone[w], w))

    def add(omit, stay, value, least):
        tree.append({"omit": [TAILS[w] for w in omit], "stay": [TAILS[w] for w in stay], "value": value, "least": least, "split": None})
        if least < GOAL:
            heapq.heappush(heap, (value, len(tree) - 1, omit, stay))

    for i, w in enumerate(order):
        add([w], order[:i], *r.bound(omit=[w], stay=order[:i], out=True)[:2])
    print(f"{len(tree)} cases, {len(heap)} open, {time.time() - begin:.0f} s", flush=True)
    with Pool(3) as pool:
        running, said = {}, 0
        while (heap or running) and time.time() - begin < seconds:
            while heap and len(running) < 3:
                value, i, omit, stay = heapq.heappop(heap)
                running[i] = value, pool.apply_async(split, ((omit, stay),))
            for i, (_, job) in list(running.items()):
                if job.ready():
                    del running[i]
                    (omit, stay), best = job.get()
                    if best is None:
                        print("a solution without halves, to be looked at:", omit, stay, flush=True)
                        continue
                    _, w, a, b = best
                    tree[i]["split"] = TAILS[w]
                    add(omit + [w], stay, *a), add(omit, stay + [w], *b)
                    if len(tree) >= said + 20:
                        said = len(tree)
                        low = min([h[0] for h in heap] + [v for v, _ in running.values()], default=GOAL)
                        print(f"{len(tree)} cases, {len(heap) + len(running)} open, bound {low:.3f}, {time.time() - begin:.0f} s", flush=True)
                        Path(out).write_text(json.dumps(tree))
            time.sleep(0.05)
        low = min([h[0] for h in heap] + [v for v, _ in running.values()], default=GOAL)
        print(f"end: {len(tree)} cases, {len(heap) + len(running)} open, bound {low:.3f}, {time.time() - begin:.0f} s", flush=True)
        Path(out).write_text(json.dumps(tree))
        pool.terminate()


def halves(x, known):
    return sorted((w for w, v in x.items() if 0.02 < v < 0.98 and w not in known), key=lambda w: (abs(x[w] - 0.5), w))


def solved(omit, stay):
    value, least, x, _, _ = HERE.bound(omit=omit, stay=stay, out=True)
    return value, least, halves(x, set(omit) | set(stay))[:40]


def quick(task):
    omit, stay, order = task
    if order is None:
        order = solved(omit, stay)[2]
    guard, best = [w for w in order if w in HERE.guard][:2], None
    for w in guard + [w for w in order if w not in guard][:3 - len(guard)]:
        a, b = solved(omit + [w], stay), solved(omit, stay + [w])
        score = min(a[0], b[0], GOAL), a[0] + b[0]
        if best is None or score > best[0]:
            best = score, w, a, b
    return best


def finish(r, seconds, file, out):
    import heapq
    import json
    from multiprocessing import Pool
    global HERE
    HERE = r
    tree, begin, heap, running, said = json.loads(Path(file).read_text()), time.time(), [], {}, 0
    for i, c in enumerate(tree):
        if c["split"] is None and c["least"] < GOAL:
            heapq.heappush(heap, (c["value"], i, [INDEX[w] for w in c["omit"]], [INDEX[w] for w in c["stay"]], None))
    print(f"{len(tree)} cases, {len(heap)} open", flush=True)

    def note(at):
        low = min([h[0] for h in heap] + [v[0] for v in running.values()], default=GOAL)
        print(f"{at}{len(tree)} cases, {len(heap) + len(running)} open, bound {low:.3f}, {time.time() - begin:.0f} s", flush=True)
        Path(out).write_text(json.dumps(tree))

    with Pool(4) as pool:
        while (heap or running) and time.time() - begin < seconds:
            while heap and len(running) < 4:
                value, i, omit, stay, order = heapq.heappop(heap)
                running[i] = value, omit, stay, pool.apply_async(quick, ((omit, stay, order),))
            for i, (_, omit, stay, job) in list(running.items()):
                if not job.ready():
                    continue
                best = job.get()
                assert best is not None, "a solution without halves"
                del running[i]
                _, w, a, b = best
                tree[i]["split"] = TAILS[w]
                for o, k, (value, least, order) in ((omit + [w], stay, a), (omit, stay + [w], b)):
                    tree.append({"omit": [TAILS[v] for v in o], "stay": [TAILS[v] for v in k], "value": value, "least": least, "split": None})
                    if least < GOAL:
                        heapq.heappush(heap, (value, len(tree) - 1, o, k, order))
                if len(tree) >= said + 50:
                    said = len(tree)
                    note("")
            time.sleep(0.02)
        note("end: ")
        pool.terminate()


def again(task):
    return HERE.bound(omit=task[0], stay=task[1], out=True)[1]


def verify(r, file):
    """The cases cover everything: at first one protected tail is missing and those before it are there, and each split has both parts."""
    import json
    from multiprocessing import Pool
    global HERE
    HERE = r
    tree = {}
    for c in json.loads(Path(file).read_text()):
        key = tuple(INDEX[w] for w in c["omit"]), tuple(INDEX[w] for w in c["stay"])
        assert key not in tree
        tree[key] = c["split"]
    first = sorted((k for k in tree if len(k[0]) == 1 and set(k[1]) <= set(r.guard) and len(set(k[0]) & set(r.guard)) == 1),
                   key=lambda k: len(k[1]))
    order = max((k[1] + k[0] for k in first if len(k[1]) == len(r.guard) - 1), default=())
    assert set(order) == set(r.guard) and len(order) == 56
    todo, leaves = [((w,), order[:i]) for i, w in enumerate(order)], []
    seen = 0
    while todo:
        omit, stay = todo.pop()
        split, seen = tree[omit, stay], seen + 1
        if split is None:
            leaves.append((list(omit), list(stay)))
        else:
            w = INDEX[split]
            assert w not in omit + stay
            todo += [(omit + (w,), stay), (omit, stay + (w,))]
    assert seen == len(tree)
    with Pool(4) as pool:
        least = min(pool.imap_unordered(again, leaves, chunksize=8))
    print(f"{seen} cases, {len(leaves)} not split, all of them have {least} or more")


def cases(r, least, out):
    """A tree of cases with few leaves: each has a bound of `least` or more. The tails to split by are those that help most alone."""
    import json
    leaves = []

    def tree(omit, stay):
        need = least - 1 + 0.06  # Weights of 16 bits lose a little.
        if r.bound(omit=omit, stay=stay)[0] >= need:
            leaves.append((omit, stay))
            return {"omit": [TAILS[w] for w in omit], "stay": [TAILS[w] for w in stay]}
        alone = {w: r.bound(omit=omit + [w], stay=stay)[0] for w in r.guard if w not in omit + stay}
        order, more = sorted(alone, key=lambda w: (-alone[w], w)), []
        while r.bound(omit=omit, stay=stay + more)[0] < need:
            more.append(order[len(more)])
        for w in list(more):
            if r.bound(omit=omit, stay=stay + [v for v in more if v != w])[0] >= need:
                more.remove(w)
        print("  " * len(omit) + f"without {[TAILS[w] for w in omit]}: split by {[TAILS[w] for w in more]}", flush=True)
        leaves.append((omit, stay + more))
        node = {"omit": [TAILS[w] for w in omit], "stay": [TAILS[w] for w in stay + more]}
        for i in reversed(range(len(more))):
            node = {"split": TAILS[more[i]], "without": tree(omit + [more[i]], stay + more[:i]), "with": node}
        return node

    found = tree([], [])
    print(len(leaves), "cases")
    Path(out).write_text(json.dumps(found))


def lean(r, least, file):
    import json
    frozen = [w for w in r.tails if w not in r.free]
    listed = lambda tails: "[" + ", ".join("[" + ", ".join(str(int(x) - 1) for x in w) + "]" for w in tails) + "]"  # noqa: E731
    assert frozen[0] == EMPTY
    frozen = frozen[1:]
    lines = ["0".join(TAILS[w] for w in frozen[i:i + 14]) for i in range(0, len(frozen), 14)]
    head = '''import Cleap.Tests.{0}

/-!
# Cleap.Tests.REP176{1}: {2} (step REP176)

doc/TASK-LEAN-AFTER-1440.md; results in doc/reports/REPORT-REP176.md. From `scripts/rep176/cross.py`; nothing relies on how the {3} found.
-/

namespace Cleap.Tests.REP176

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

'''
    foot = "\nend Cleap.Tests.REP176\n"
    Path("Cleap/Tests/REP176Frozen.lean").write_text(head.format("REP163Data", "Frozen", "the tails that stay in the region", "tails were")
        + "/-- The tails of step REP142's list outside of the region. -/\ndef frozen : List (List (Fin 7)) := [] :: [\n  "
        + ",\n  ".join(lines) + "].flatMap REP63Seven.line\n" + foot)
    names, frozen = [], [EMPTY] + frozen

    def leaf(node):
        omit, stay = ([INDEX[w] for w in node[k]] for k in ("omit", "stay"))
        _, _, _, y, _ = r.bound(omit=omit, stay=stay)
        found = [0] * len(DEMANDS)
        for d, v in y.items():
            found[d] = v * 0xFFFF // CAP
        carried = [sum(found[d] for d in a) for a in ASKS]
        assert max(v for w, v in enumerate(carried) if w not in omit) <= 0xFFFF
        assert all(carried[w] == 0 for w in frozen + stay)
        have = len(frozen) + len(stay)
        assert 0xFFFF * (len(r.tails) - len(r.free) + least - 1) < sum(found) + 0xFFFF * have
        name = f"Case{len(names)}"
        names.append(name)
        weights_ = [0 if not w else found[DEMANDS[w[0], w[1:]]] for w in words()]
        Path(f"Cleap/Tests/REP176{name}.lean").write_text(head.format(f"REP176Case{len(names) - 2}" if len(names) > 1 else "REP176Data", name, "one case of the lower bound", "weights were") + f'''namespace {name}

/-- The weights. -/
def weights : List Nat := read 16 {numbers(weights_, 4, 30)}

/-- These are there. -/
def stay : List (List (Fin 7)) := {listed(node["stay"])}

/-- These are not. -/
def omit_ : List (List (Fin 7)) := {listed(node["omit"])}

theorem done : Nat.beq (walk cap 7 [] (start (trie weights) fields) (plain omit_) (plain (frozen ++ stay))) ({sum(found)} + 1) = true := by decide +kernel

/-- **The bound for this case.** -/
theorem least {{ws : List (List (Fin 7))}} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (there : ∀ w ∈ stay, w ∈ ws)
    (no : ∀ w ∈ omit_, w ∉ ws) : {len(frozen) + least} ≤ ws.length :=
  case_least (N := trie weights) (k := {sum(found)}) (n := {len(frozen) + least - 1}) done (by decide +kernel) (by decide +kernel) h kept there no

end {name}
''' + foot)
        return name

    def proof(node, known, depth):
        pad = "  " * depth
        if "split" not in node:
            name = leaf(node)
            both = [" ".join(["all_nil"] if not tails else []) or "(" + "all_cons " + " (all_cons ".join(known[w] for w in tails)
                    + " all_nil" + ")" * len(tails) for tails in (node["stay"], node["omit"])]
            return f"{pad}exact {name}.least h kept {both[0]} {both[1]}\n"
        w = node["split"]
        h = "h" + w
        term = "[" + ", ".join(str(int(x) - 1) for x in w) + "]"
        return (f"{pad}by_cases {h} : ({term} : List (Fin 7)) ∈ ws\n{pad}· " + proof(node["with"], known | {w: h}, depth + 1).lstrip()
                + f"{pad}· " + proof(node["without"], known | {w: h}, depth + 1).lstrip())

    text = proof(json.loads(Path(file).read_text()), {}, 1)
    Path("Cleap/Tests/REP176Region.lean").write_text(head.format("REP176" + names[-1], "Region", "the lower bound for the region", "cases were")
        + f"""/-- **A full list with the tails `frozen` has {len(frozen) + least} tails or more.** In each case these weights show it. -/
theorem cross {{ws : List (List (Fin 7))}} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : {len(frozen) + least} ≤ ws.length := by
""" + text + foot)
    print(len(names), "cases")


def cycles(r, x):
    """Odd sets of demands that the solution violates, the most violated first."""
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import dijkstra
    # The points are the tails that the solution uses. Two that serve a demand are joined by it. What is left for the others of its tails
    # is the length. An odd way back to a tail that is shorter than 1 has demands that violate the condition.
    used = sorted(w for w, v in x.items() if v > 1e-6)
    place, n, link = {w: i for i, w in enumerate(used)}, len(used), {}
    for d in r.open:
        here = [w for w in SERVERS[d] if w in place]
        for v in here:
            for w in here:
                if v < w:
                    k, c = (place[v], place[w]), max(1e-9, sum(x[u] for u in here if u != v and u != w))
                    if c < 1 and c < link.get(k, (1.0, d))[0]:
                        link[k] = c, d
    i, j = np.array([k[0] for k in link]), np.array([k[1] for k in link])
    c = np.array([v[0] for v in link.values()])
    g = coo_matrix((np.tile(c, 4), (np.concatenate([i, j, i + n, j + n]), np.concatenate([j + n, i + n, j, i]))), (2 * n, 2 * n)).tocsr()
    found = {}
    for lot in range(0, n, 256):
        starts = np.arange(lot, min(n, lot + 256))
        far, before = dijkstra(g, indices=starts, return_predecessors=True, limit=1.0)
        for k, s in enumerate(starts):
            if far[k, s + n] < 1:
                at, way = s + n, []
                while at != s:
                    last = before[k, at]
                    way.append(link[min(at % n, last % n), max(at % n, last % n)][1])
                    at = last
                odd = {d for d in way if way.count(d) % 2}
                if len(odd) % 2 and len(odd) >= 3:
                    found[frozenset(odd)] = 0.0
    for s in found:
        touch = {w for d in s for w in SERVERS[d] if x.get(w, 0.0) > 0}
        found[s] = (len(s) + 1) / 2 - sum(x[w] * ((len(s & set(ASKS[w])) + 1) // 2) for w in touch)
    return sorted((s for s in found if found[s] > 1e-3), key=lambda s: (-found[s], sorted(s))), found


def cuts(r, seconds, out):
    begin, sets, before = time.time(), [], 0.0
    while time.time() - begin < seconds:
        value, least, x, y, z = r.bound(out=True, guard=True, cuts=sets)
        sizes = sorted(len(s) for s, v in zip(sets, z[1:] if EMPTY in r.free else z) if v)
        print(f"{len(sets)} sets: {value:.3f}, so {least}; {len(sizes)} sets have weight, the largest has {max(sizes, default=0)} demands; "
              f"{time.time() - begin:.0f} s", flush=True)
        Path(out).write_text("\n".join(" ".join(map(str, sorted(s))) for s in sets) + "\n")
        if value - before < 0.005 and sets:
            break
        before = value
        new, how = cycles(r, x)
        print(f"  {len(new)} violated, by {how[new[0]] if new else 0:.3f} at most", flush=True)
        if not new:
            break
        known = set(sets)
        sets += [s for s in new if s not in known][:1500]


def near(r, now, count, dice, start=None):
    """Tails of the completion that are near each other: they grow from one, by the tails that serve demands of two."""
    now = set(now)
    chosen, edge = set(), [dice.choice(sorted(now)) if start is None else start]
    while len(chosen) < min(count, len(now)):
        if not edge:
            edge.append(dice.choice(sorted(now - chosen)))
        w = edge.pop(dice.randrange(len(edge)))
        if w in chosen:
            continue
        chosen.add(w)
        for d in ASKS[w]:
            for v in SERVERS[d]:
                edge += [u for e in ASKS[v] for u in SERVERS[e] if u in now and u not in chosen][:3]
        edge = list(dict.fromkeys(edge))
    return chosen


def full(r, now):
    result = [w for w in r.tails if w not in r.free] + sorted(now)
    return EMPTY in result and len(set(result)) == len(result) and {d for w in result for d in ASKS[w]} == set(range(len(DEMANDS)))


def walk(r, seconds, seed):
    from ortools.sat.python import cp_model
    dice, begin, now, steps, moved, unfinished = random.Random(seed), time.time(), set(r.free), 0, 0, 0
    while time.time() - begin < seconds:
        part = near(r, now, 80, dice)
        done = {d for w in now - part for d in ASKS[w]} | r.kept
        demands = [d for d in r.open if d not in done]
        m = cp_model.CpModel()
        x = {w: m.new_bool_var("") for w in sorted({w for d in demands for w in SERVERS[d]} | (part & {EMPTY})) if w not in now - part}
        for d in demands:
            m.add_bool_or([x[w] for w in SERVERS[d] if w in x])
        if EMPTY in part:
            m.add(x[EMPTY] == 1)
        m.minimize(sum(x.values()))
        for w in x:
            m.add_hint(x[w], w in part)
        s = cp_model.CpSolver()
        s.parameters.num_workers, s.parameters.max_time_in_seconds, s.parameters.random_seed = 1, 20.0, seed
        status = s.solve(m)
        steps += 1
        unfinished += status != cp_model.OPTIMAL
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE) or s.objective_value > len(part):
            continue
        new = {w for w in x if s.value(x[w])}
        if len(new) == len(part):
            # As many tails, but others: random prices, and those that are there now cost more.
            m.add(sum(x.values()) <= len(part))
            m.clear_hints()
            for w in x:
                m.add_hint(x[w], w in part)
            m.minimize(sum((dice.randrange(10) + (10 if w in now else 0)) * x[w] for w in x))
            s.parameters.max_time_in_seconds = 3.0
            if s.solve(m) in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                new = {w for w in x if s.value(x[w])}
        new |= now - part
        moved += new != now
        if len(new) < len(now):
            assert full(r, new)
            print(f"SHORTER: {len(new)}:", " ".join(TAILS[w] or "0" for w in sorted(new)), flush=True)
        now = new
        if steps % 20 == 0:
            print(f"seed {seed}, {steps} steps, {unfinished} unfinished, {moved} moved, {len(now)} tails, {len(r.free - now)} left out, "
                  f"{sum(w not in now for w in r.guard)} protected, {time.time() - begin:.0f} s", flush=True)
    assert full(r, now)
    print(f"seed {seed}, end: {steps} steps, {unfinished} unfinished, {moved} moved, {len(now)} tails, {len(r.free - now)} left out, "
          f"{sum(w not in now for w in r.guard)} protected", flush=True)


def forced(r, seconds, size):
    from ortools.sat.python import cp_model
    more = []
    for p in r.guard:
        part = near(r, r.free, size, random.Random(p), p)
        done = {d for w in r.free - part for d in ASKS[w]} | r.kept
        demands = [d for d in r.open if d not in done]
        m = cp_model.CpModel()
        x = {w: m.new_bool_var("") for w in sorted({w for d in demands for w in SERVERS[d]} | (part & {EMPTY})) if w not in r.free - part}
        for d in demands:
            m.add_bool_or([x[w] for w in SERVERS[d] if w in x])
        if EMPTY in part:
            m.add(x[EMPTY] == 1)
        m.add(x[p] == 0)
        for w in x:
            m.add_hint(x[w], w in part)
        m.minimize(sum(x.values()))
        s = cp_model.CpSolver()
        s.parameters.num_workers, s.parameters.max_time_in_seconds, s.parameters.random_seed = 4, seconds, 1
        status = s.solve(m)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print(f"without {TAILS[p] or '0'}: {s.status_name(status)}, no repair found", flush=True)
            continue
        new = {w for w in x if s.value(x[w])} | (r.free - part)
        assert full(r, new)
        more.append(len(new) - len(r.free))
        print(f"without {TAILS[p] or '0'}: {len(new) - len(r.free):+d}, bound {s.best_objective_bound - len(part):+.0f}, "
              f"{len(r.free - new)} left out, {s.status_name(status)}, {s.wall_time:.0f} s", flush=True)
        if len(new) < len(r.free):
            print(f"SHORTER: {len(new)}:", " ".join(TAILS[w] or "0" for w in sorted(new)), flush=True)
    print("tails more, and how often:", {k: more.count(k) for k in sorted(set(more))})


def whole(r, seconds):
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    x = {w: m.new_bool_var("") for w in sorted({w for d in r.open for w in SERVERS[d]} | (r.free & {EMPTY}))}
    for d in r.open:
        m.add_bool_or([x[w] for w in SERVERS[d]])
    if EMPTY in r.free:
        m.add(x[EMPTY] == 1)
    m.add(sum(x[w] for w in r.free if w in x) <= len(r.free) - OUT)
    m.add_bool_or([x[w].negated() for w in r.guard if w in x])
    m.add(sum(x.values()) <= len(r.free) - 1)
    m.minimize(sum(x.values()))
    s = cp_model.CpSolver()
    s.parameters.num_workers, s.parameters.max_time_in_seconds, s.parameters.random_seed = 4, seconds, 1
    status = s.solve(m)
    print(f"{s.status_name(status)}, bound {s.best_objective_bound:.0f}, {s.wall_time:.0f} s")
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        now = {w for w in x if s.value(x[w])}
        assert full(r, now)
        print(f"SHORTER: {len(now)}:", " ".join(TAILS[w] or "0" for w in sorted(now)))
    elif status == cp_model.UNKNOWN:
        print("The time ended. This proves nothing beyond the bound.")


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    command, first, second, *more = sys.argv[1:]
    here = Region(first, second)
    if command == "region":
        region(here)
    elif command == "plain":
        plain(here)
    elif command == "branch":
        branch(here)
    elif command == "deep":
        deep(here, float(more[0]), more[1])
    elif command == "finish":
        finish(here, float(more[0]), more[1], more[2])
    elif command == "verify":
        verify(here, more[0])
    elif command == "cases":
        cases(here, int(more[0]), more[1])
    elif command == "lean":
        lean(here, int(more[0]), more[1])
    elif command == "cuts":
        cuts(here, float(more[0]), more[1])
    elif command == "walk":
        walk(here, float(more[0]), int(more[1]))
    elif command == "forced":
        forced(here, float(more[0]), int(more[1]))
    elif command == "whole":
        whole(here, float(more[0]))
