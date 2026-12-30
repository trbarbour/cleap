#!/usr/bin/env python3
"""Step REP188: can the second large region of step REP163, with 1,383 tails, have a shorter completion?

    python3 scripts/rep188/second.py region LIST OTHER [FIRST]         the region and its first bounds; FIRST is the first control
    python3 scripts/rep188/second.py branch LIST OTHER OUT             one case for each protected tail
    python3 scripts/rep188/second.py deep LIST OTHER SECONDS IN OUT    splits the cases with the lowest bounds
    python3 scripts/rep188/second.py walk LIST OTHER SECONDS SEED      exact searches in parts, with equal exchanges
    python3 scripts/rep188/second.py check LIST OTHER TREE             the tree covers everything, and each open case is solved again

LIST is step REP142's list with 1,988 tails, OTHER the second control of step REP153 with 1,994. Nothing is taken from the scripts of
steps REP163 and REP176: the tails, demands, region and programs are written again from their definitions.

A tail is a word of different fields, 1 to 7. A demand is a field m and a tail u without m; a tail serves it if it is u once m is taken
out. A list is full if it has the empty tail and serves all demands. The region is what LIST has and OTHER hasn't, and each tail of LIST
that serves a demand which LIST serves twice or more. All others stay. A completion serves what those leave open.

Step REP163 proves in Lean that a list shorter than LIST leaves out one of 56 protected tails. So the cases are: a protected tail is
missing, and those before it are there. Each bound is a linear program, rounded and checked in whole numbers: each demand has a weight,
no tail that may be used carries more than CAP, and a tail that is there counts as a whole one.

The plan, committed before the first run on this region with this script. Known before: 1,383 tails, bound 1,365 (REP163, REP176).
1. `region`, once: the numbers have to agree with the known ones.
2. The conditional run, in `region` too, and labelled so: step REP176's program says, without a proof in Lean, that nothing shorter keeps the
   929 tails outside of the first region. Then a shorter completion leaves out one of those. This is one more row. Nothing else uses it.
3. `branch`, once: the 56 cases, ordered by the bound of each alone, the highest first. All of it is unconditional.
4. `deep`, once, one hour, four processes: always the case with the lowest bound is split, by the best of three tails whose value is
   nearest to a half, two of them protected if there are any.
5. `walk`, four runs of 15 minutes, seeds 1 to 4, one thread each: 80 tails near each other are free, the shortest completion is
   searched, 20 s at most; if it is as long, random prices choose another, 3 s at most.
6. Lean: the weights of the cases that show the best bound that few cases can show, in one walk with lanes (step REP187).
No timings run beside the searches. Success: a list with 1,987 tails or fewer, checked against all demands, or a bound of 1,366 or more.
A search that ends by its time says so and proves nothing. A gap that is left is reported as it is.
"""
import heapq
import json
import random
import re
import sys
import time
from itertools import permutations
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CAP = 1 << 30
TAILS = ["".join(p) for n in range(8) for p in permutations("1234567", n)]
ASKS = {w: [(m, w.replace(m, "")) for m in "1234567"] for w in TAILS}
SERVERS = {}
for _w, _a in ASKS.items():
    for _d in _a:
        SERVERS.setdefault(_d, []).append(_w)


def full(tails):
    return "" in tails and len(set(tails)) == len(tails) and {d for w in tails for d in ASKS[w]} == set(SERVERS)


def read(file):
    tails = [w.replace("0", "") for w in Path(file).read_text().split()]
    assert full(tails)
    return tails


def protected():
    """The 56 tails of step REP163."""
    text = (ROOT / "Cleap/Tests/REP163StayTails.lean").read_text()
    found = re.search(r"def stay : List \(List \(Fin 7\)\) := \[(.*?)\]\.flatMap", text, re.S)[1]
    tails = re.findall(r"[1-7]+", found)
    assert len(set(tails)) == len(tails) == 56
    return tails


class Region:
    def __init__(self, file, other):
        self.tails, there, served = read(file), set(read(other)), {}
        for w in self.tails:
            for d in ASKS[w]:
                served[d] = served.get(d, 0) + 1
        self.free = {w for w in self.tails if w not in there or any(served[d] > 1 for d in ASKS[w])}
        self.stay = [w for w in self.tails if w not in self.free]
        done = {d for w in self.stay for d in ASKS[w]}
        self.open = [d for d in SERVERS if d not in done]
        self.guard = [w for w in protected() if w in self.free]

    def bound(self, omit=(), stay=(), some=(), weights=False):
        """The checked bound, and the solution. `some`: one of these tails is missing."""
        import highspy
        import numpy as np
        out, done = set(omit), {d for w in stay for d in ASKS[w]}
        demands = [d for d in self.open if d not in done]
        use = sorted({w for d in demands for w in SERVERS[d]} - out)
        place = {w: j for j, w in enumerate(use)}
        rows = [[place[w] for w in SERVERS[d] if w in place] for d in demands]
        assert all(rows)
        low, high, n = [1.0] * len(rows), [np.inf] * len(rows), len(rows)
        if "" in place and "" in self.free and "" not in stay:
            rows.append([place[""]]), low.append(1.0), high.append(np.inf)
        if some:
            rows.append([place[w] for w in some]), low.append(-np.inf), high.append(len(some) - 1.0)
        h = highspy.Highs()
        for option, value in {"output_flag": False, "solver": "ipm", "run_crossover": "off", "threads": 1}.items():
            h.setOptionValue(option, value)
        p = highspy.HighsLp()
        p.num_col_, p.num_row_ = len(use), len(rows)
        p.col_cost_, p.col_lower_, p.col_upper_ = np.ones(len(use)), np.zeros(len(use)), np.full(len(use), np.inf)
        p.row_lower_, p.row_upper_ = np.array(low), np.array(high)
        p.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        p.a_matrix_.start_ = np.cumsum([0] + [len(r) for r in rows])
        p.a_matrix_.index_ = np.array([j for r in rows for j in r])
        p.a_matrix_.value_ = np.ones(sum(len(r) for r in rows))
        h.passModel(p)
        h.run()
        assert h.getModelStatus() == highspy.HighsModelStatus.kOptimal
        solution = h.getSolution()
        x, y = dict(zip(use, solution.col_value)), list(solution.row_dual)
        # Whole numbers from here. The weight of the row `some` counts against the bound, so it is rounded up.
        price = -(int(-y.pop() * CAP) + 1) if some else 0
        weight = [max(0, int(v * CAP)) for v in y]
        load = [0] * len(use)
        for r, v in zip(rows, weight + ([price] if some else [])):
            for j in r:
                load[j] += v
        top = max(CAP, max(load))
        total = sum(weight) + price * (len(some) - 1 if some else 0)
        assert total > 0
        value = total / top + len(stay)
        if weights:
            return {d: v * 0xFFFF // top for d, v in zip(demands, weight)}
        return value, -(-total // top) + len(stay), x


HERE = None


def solve(task):
    value, least, x = HERE.bound(*task)
    known = set(task[0]) | set(task[1])
    half = sorted((w for w, v in x.items() if 0.02 < v < 0.98 and w not in known), key=lambda w: (abs(x[w] - 0.5), w))
    return value, least, half[:40]


def split(task):
    """The best of three tails to split by, with both parts."""
    omit, stay, half = task
    guard = [w for w in half if w in HERE.guard][:2]
    best = None
    for w in guard + [w for w in half if w not in guard][:3 - len(guard)]:
        a, b = solve((omit + [w], stay)), solve((omit, stay + [w]))
        score = min(a[0], b[0], len(HERE.free)), a[0] + b[0]
        if best is None or score > best[0]:
            best = score, w, a, b
    return best


def region(r, first):
    begin = time.time()
    print(f"list {len(r.tails)}, region {len(r.free)}, {len(r.stay)} stay, {len(r.open)} open demands, "
          f"{len(r.guard)} of the 56 protected tails are in the region")
    value, least, x = r.bound()
    print(f"bound {value:.3f}, so {least}; {time.time() - begin:.0f} s", flush=True)
    if first:
        some = [w for w in Region(sys.argv[2], first).stay if w in r.free]
        value, least, _ = r.bound(some=some)
        print(f"CONDITIONAL on step REP176's unproved 1,059, one of {len(some)} tails is missing: {value:.3f}, so {least}")


def branch(r, out):
    begin = time.time()
    with Pool(4) as pool:
        alone = dict(zip(r.guard, pool.map(solve, [([w], []) for w in r.guard], chunksize=1)))
        print(f"alone: {min(v[0] for v in alone.values()):.3f} to {max(v[0] for v in alone.values()):.3f}, {time.time() - begin:.0f} s", flush=True)
        order = sorted(r.guard, key=lambda w: (-alone[w][0], w))
        tasks = [([w], order[:i]) for i, w in enumerate(order)]
        found = pool.map(solve, tasks, chunksize=1)
    tree = [{"omit": o, "stay": s, "value": v, "least": n, "half": h, "split": None} for (o, s), (v, n, h) in zip(tasks, found)]
    Path(out).write_text(json.dumps(tree))
    values = [c["least"] for c in tree]
    print(f"{len(tree)} cases, bound {min(c['value'] for c in tree):.3f}, so {min(values)}; {time.time() - begin:.0f} s")
    print("bounds, and how often:", {v: values.count(v) for v in sorted(set(values))})


def deep(r, seconds, file, out):
    tree, begin, goal, running = json.loads(Path(file).read_text()), time.time(), len(r.free), {}
    heap = [(c["value"], i) for i, c in enumerate(tree) if c["split"] is None and c["least"] < goal]
    heapq.heapify(heap)
    said = begin

    def note(at):
        low = min([h[0] for h in heap] + [v for v, _ in running.values()], default=goal)
        print(f"{at}{len(tree)} cases, {len(heap) + len(running)} open, bound {low:.3f}, {time.time() - begin:.0f} s", flush=True)
        Path(out).write_text(json.dumps(tree))

    with Pool(4) as pool:
        while (heap or running) and time.time() - begin < seconds:
            while heap and len(running) < 4:
                value, i = heapq.heappop(heap)
                running[i] = value, pool.apply_async(split, ((tree[i]["omit"], tree[i]["stay"], tree[i]["half"]),))
            for i, (_, job) in list(running.items()):
                if not job.ready():
                    continue
                best, c = job.get(), tree[i]
                assert best is not None, "a solution without halves"
                del running[i]
                _, w, a, b = best
                c["split"] = w
                for o, s, (value, least, half) in ((c["omit"] + [w], c["stay"], a), (c["omit"], c["stay"] + [w], b)):
                    tree.append({"omit": o, "stay": s, "value": value, "least": least, "half": half, "split": None})
                    if least < goal:
                        heapq.heappush(heap, (value, len(tree) - 1))
            if time.time() - said > 120:
                said = time.time()
                note("")
            time.sleep(0.02)
        note("end: ")
        pool.terminate()


def check(r, file):
    """At first one protected tail is missing and those before it are there. Each split has both parts. Then all open cases again."""
    tree = {(tuple(c["omit"]), tuple(c["stay"])): c for c in json.loads(Path(file).read_text())}
    order = max((k[1] + k[0] for k in tree if len(k[0]) == 1 and len(k[1]) == 55 and set(k[0] + k[1]) == set(r.guard)), default=())
    assert set(order) == set(r.guard) == set(protected()), "a shorter list leaves out one of the 56, so all have to be cases"
    todo, leaves, seen = [((w,), order[:i]) for i, w in enumerate(order)], [], 0
    while todo:
        omit, stay = todo.pop()
        w, seen = tree[omit, stay]["split"], seen + 1
        if w is None:
            leaves.append((list(omit), list(stay)))
        else:
            assert w not in omit + stay
            todo += [(omit + (w,), stay), (omit, stay + (w,))]
    assert seen == len(tree)
    with Pool(4) as pool:
        least = min(v[1] for v in pool.imap_unordered(solve, leaves, chunksize=4))
    print(f"{seen} cases, {len(leaves)} not split, all of them have {least} or more")


def near(now, count, dice):
    """Tails of the completion that are near each other: two are if they serve demands of one third tail."""
    chosen, edge = set(), [dice.choice(sorted(now))]
    while len(chosen) < count:
        w = edge.pop(dice.randrange(len(edge))) if edge else dice.choice(sorted(now - chosen))
        if w not in chosen:
            chosen.add(w)
            edge = list(dict.fromkeys(edge + [u for d in ASKS[w] for v in SERVERS[d] for e in ASKS[v] for u in SERVERS[e]
                                              if u in now and u not in chosen]))
    return chosen


def walk(r, seconds, seed):
    from ortools.sat.python import cp_model
    dice, begin, now, steps, moved, unfinished = random.Random(seed), time.time(), set(r.free), 0, 0, 0
    kept = {d for w in r.stay for d in ASKS[w]}

    def note(at):
        print(f"seed {seed}, {at}{steps} steps, {unfinished} unfinished, {moved} moved, {len(now)} tails, {len(r.free - now)} left out, "
              f"{sum(w not in now for w in r.guard)} protected, {time.time() - begin:.0f} s", flush=True)

    while time.time() - begin < seconds:
        part = near(now, 80, dice)
        rest = now - part
        done = kept | {d for w in rest for d in ASKS[w]}
        demands = [d for d in r.open if d not in done]
        m = cp_model.CpModel()
        x = {w: m.new_bool_var("") for w in sorted({w for d in demands for w in SERVERS[d]} | (part & {""}))}
        for d in demands:
            m.add_bool_or([x[w] for w in SERVERS[d]])
        if "" in part:
            m.add(x[""] == 1)
        for w in x:
            m.add_hint(x[w], w in part)
        m.minimize(sum(x.values()))
        s = cp_model.CpSolver()
        s.parameters.num_workers, s.parameters.max_time_in_seconds, s.parameters.random_seed = 1, 20.0, seed
        status = s.solve(m)
        steps, unfinished = steps + 1, unfinished + (status != cp_model.OPTIMAL)
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) and s.objective_value <= len(part):
            new = {w for w in x if s.value(x[w])}
            if len(new) == len(part):
                m.add(sum(x.values()) <= len(part))
                m.minimize(sum((dice.randrange(10) + (10 if w in now else 0)) * x[w] for w in x))
                s.parameters.max_time_in_seconds = 3.0
                if s.solve(m) in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                    new = {w for w in x if s.value(x[w])}
            new |= rest
            moved += new != now
            if len(new) < len(now):
                assert full(r.stay + sorted(new))
                print(f"SHORTER: {len(r.stay) + len(new)}:", " ".join(w or "0" for w in r.stay + sorted(new)), flush=True)
            now = new
        if steps % 50 == 0:
            note("")
    assert full(r.stay + sorted(now))
    note("end: ")


def few(r, least, out):
    """Few cases that show a bound for Lean: the best protected tails, one missing and those before it there, and at last all of them there."""
    need = least - 1 + 0.06  # Weights of 16 bits lose a little.
    with Pool(4) as pool:
        alone = dict(zip(r.guard, pool.map(solve, [([w], []) for w in r.guard], chunksize=1)))
        order = sorted(r.guard, key=lambda w: (-alone[w][0], w))
        sizes = [n for n in range(1, 57) if n % 4 == 0]
        there = dict(zip(sizes, pool.map(solve, [([], order[:n]) for n in sizes], chunksize=1)))
    print("alone:", [round(alone[w][0], 2) for w in order])
    print("the first there:", {n: round(v[0], 2) for n, v in there.items()})
    n = next((n for n in sizes if there[n][0] >= need), None)
    Path(out).write_text(json.dumps({"order": order, "alone": [alone[w][0] for w in order], "there": {n: v[0] for n, v in there.items()}}))
    print(f"{least}: {n} tails there")


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    command, *files = sys.argv[1:3 + 1]
    more = sys.argv[4:]
    HERE = Region(*files)
    if command == "region":
        region(HERE, more[0] if more else None)
    elif command == "branch":
        branch(HERE, more[0])
    elif command == "deep":
        deep(HERE, float(more[0]), more[1], more[2])
    elif command == "check":
        check(HERE, more[0])
    elif command == "few":
        few(HERE, int(more[0]), more[1])
    elif command == "walk":
        walk(HERE, float(more[0]), int(more[1]))
