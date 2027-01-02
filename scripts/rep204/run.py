#!/usr/bin/env python3
"""Step REP204: the patterns of four absent lists with two fields or more in all lists, that steps REP197A and REP196 leave. Outside Lean.

Needs python-sat. Nothing in Lean relies on it. It uses step REP196's look.py: the 54 ways to put two tight faces together, and its search for
one face.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep204/run.py DIR --list    the 230 classes, half a minute
    python3 scripts/rep204/run.py DIR --shard 0/4                                          one of four parts; each goes on where it stopped
    python3 scripts/rep204/run.py DIR --all-ways TEXT                                      a control: no symmetry is used for this class
    python3 scripts/rep204/run.py DIR --class TEXT                                         a control: any class, such as '156 256 356 456'
    python3 scripts/rep204/run.py DIR --whole 0/4                                          one search for the whole table of each choice
    python3 scripts/rep204/run.py DIR --control                                            a table that is there, and one that isn't
    python3 scripts/rep204/run.py DIR --report                                             what is done

DIR/faces-*.jsonl has every search: the way, the field, the lists, and the answer: false if there is no such face, a table if there is, null
with the number of conflicts if the search was stopped. DIR/classes-*.jsonl has for each class the choices that no search excludes. A stopped search leaves its choices.
DIR/whole-*.jsonl has for each class the choices for which there is a table for all seven fields, with its tails, or a stopped search.
"""
import argparse
import json
import sys
import time
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

from pysat.solvers import Glucose4

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / d) for d in ("rep196", "rep197a")]
import look  # noqa: E402

BUDGETS = 2_000, 50_000, 2_000_000  # conflicts: a choice that a short search excludes needs no long one
STARS = {"156 256 356 456", "0156 256 356 456"}


class Kept(Glucose4):
    """A solver that look.py fills and doesn't throw away. The clauses for some absent lists are the same for all ways."""
    last: "Kept"

    def __exit__(self, *_):
        pass

    def solve(self, *_, **__):
        Kept.last = self
        return True


look.Cadical153 = Kept


@lru_cache(maxsize=64)
def prepared(fields: str, lists: tuple) -> tuple[Kept, list[str]]:
    look.possible(fields, lists, None)
    return Kept.last, look.words(fields)


def search(table: frozenset, fields: str, lists: tuple, budget: int = BUDGETS[-1]) -> object:
    """False if there is no face, its tails if there is one, None if the search was stopped. The tails without g or without h are given."""
    solver, tails = prepared(fields, lists)
    given = [i if w in table else -i for i, w in enumerate(tails, 1) if "g" not in w or "h" not in w]
    solver.conf_budget(budget)
    ok = solver.solve_limited(assumptions=given)
    if not ok:
        return ok
    return " ".join(tails[v - 1] for v in solver.get_model() if 0 < v <= len(tails))


def search_any(fields, lists):
    """The tails that lack g or h of some table without these lists, for controls."""
    solver, tails = prepared(fields, lists)
    assert solver.solve_limited(), "such a table is there"
    table = {tails[v - 1] for v in solver.get_model() if 0 < v <= len(tails)}
    return frozenset(w for w in table if "g" not in w or "h" not in w)


def least(p):
    return min(tuple(sorted(sum((m >> s[j] & 1) << j for j in range(4)) for m in p)) for s in permutations(range(4)))


def text_of(p):
    return " ".join("".join(str(i) for i, m in enumerate(p) if m >> j & 1) for j in range(4))


def class_of(text):
    """The sorted masks of a class. The fields of a class may have any names, so they are sorted by their masks."""
    return least(tuple(sum((str(x) in w) << j for j, w in enumerate(text.split())) for x in range(7)))


def inventory():
    """The classes, from the programs of steps REP197 and REP197A."""
    import left
    kept = {}
    show = left.both.show

    def keep(name, classes, size):
        kept[name] = set(classes), size
        show(name, classes, size)
    left.both.show = keep
    left.both.main()
    classes, size = kept["together"]
    classes = {c for c in classes if not left.starry(c)}
    two = {c for c in classes if c.count(15) >= 2}
    named = {class_of(t) for t in look.HARD if t not in STARS}
    print(f"step REP197A leaves {sum(size[c] for c in classes)} patterns in {len(classes)} classes")
    print(f"with two fields in all lists: {sum(size[c] for c in two)} in {len(two)}")
    assert (sum(size[c] for c in classes), len(classes), len(two), len(named)) == (4393, 325, 241, 11)
    assert named <= {least(c) for c in two}, "all eleven classes are among them"
    rest = sorted(c for c in two if least(c) not in named)
    print(f"without the eleven classes of step REP196: {sum(size[c] for c in rest)} in {len(rest)}")
    assert len(rest) == 230
    return [{"class": text_of(c), "patterns": size[c], "common": c.count(15)} for c in rest]


def resumed(path: Path):
    """The file of one shard, to go on writing. A last line that was cut off, by a stop while it was written, is taken away."""
    if path.exists():
        content = path.read_bytes()
        with open(path, "r+b") as f:
            f.truncate(content.rfind(b"\n") + 1)
    return open(path, "a")


class Faces:
    """All searches so far, those of other shards too."""

    def __init__(self, out: Path, name: str):
        self.known = {}
        for path in sorted(out.glob("faces-*.jsonl")):
            for line in open(path):
                if line.endswith("\n"):
                    way, x, lists, answer, *most = json.loads(line)
                    self.learn((way, x, tuple(lists)), answer, *most)
        self.file = resumed(out / f"faces-{name}.jsonl")
        self.new = 0

    def learn(self, key, answer, most=BUDGETS[-1]):
        """An answer stays. A search that was stopped counts up to its conflicts."""
        old = self.known.get(key, (None, 0))
        if old[0] is None and (answer is not None or most > old[1]):
            self.known[key] = answer, most

    def ask(self, way, x, lists, budget):
        key = way, x, lists
        answer, most = self.known.get(key, (None, 0))
        if answer is None and most < budget:
            ways = look.ways()[way]
            answer = search(ways[0] | ways[1], look.FIVE.replace(x, "") + "gh", lists, budget)
            self.learn(key, answer, budget)
            self.file.write(json.dumps([way, x, lists, answer] + [budget] * (answer is None)) + "\n")
            self.file.flush()
            self.new += 1
        return answer


def choices_of(text, once=True):
    """For each way to name the fields 0 to 4 of the class: the lists, and for each field those that lack it."""
    assert all("5" in w and "6" in w for w in text.split()), text
    out = {}
    for place in permutations(look.FIVE):
        lists = ["".join(sorted(place[int(c)] for c in w if c in look.FIVE)) + "gh" for w in text.split()]
        out[tuple(sorted(lists)) if once else (place, tuple(lists))] = [
            (x, tuple(sorted(w for w in lists if x not in w))) for x in look.FIVE]
    return out


def run(text, faces):
    """Which choices of a class are left.."""
    start, before = time.time(), faces.new
    choices = choices_of(text)
    alive = [(w, c) for w in range(len(look.ways())) for c in choices]
    every = len(alive)
    for budget, size in product(BUDGETS, (4, 0, 3, 2, 1)):
        for x in look.FIVE:
            lists = {c: ls for c, fs in choices.items() for y, ls in fs if y == x and len(ls) == size}
            alive.sort(key=lambda a: (lists.get(a[1], ()), a))  # the same lists one after the other
            alive = [(w, c) for w, c in alive if c not in lists or faces.ask(w, x, lists[c], budget) is not False]
    stopped = [(w, c) for w, c in alive if any(faces.known[w, *f][0] is None for f in choices[c])]
    return {"class": text, "choices": every, "left": alive, "stopped": len(stopped), "searches": faces.new - before,
            "seconds": round(time.time() - start, 1)}


def whole(text):
    """One search for each choice: a table for all seven fields with the two tight faces and these lists. It says more than the faces do."""
    start, left = time.time(), []
    choices = choices_of(text)
    for lists in choices:
        for w, (a, b) in enumerate(look.ways()):
            answer = search(a | b, look.FIVE + "gh", lists)
            if answer is not False:
                left.append((w, lists, answer))
        prepared.cache_clear()  # a solver for a whole table is big, and these lists don't come back
    return {"class": text, "choices": len(choices) * len(look.ways()), "left": left, "stopped": sum(x[2] is None for x in left),
            "searches": len(choices) * len(look.ways()), "seconds": round(time.time() - start, 1)}


def control():
    """A table for six fields without two lists, found again from its tails that lack g or h, and not with one of those tails less."""
    fields, lists = "0123gh", ("012gh", "3gh", "3gh")
    known = search_any(fields, lists)
    assert search(known, fields, lists)
    for w in sorted(known):
        assert search(known - {w}, fields, lists) is False, w
    print(f"a table with {len(known)} tails without g or h; found again, and with any one of these less there is none")


def all_ways(text):
    """The same question without symmetry: all 172 ways, all 120 names, and every search is made anew. Lists keep their order."""
    sys.path.insert(0, str(HERE.parent / "rep74"))
    faces = lambda y: [look.renamed(t, look.FIVE[:i] + y + look.FIVE[i:]) for t in look.check.normal_tables(6) for i in range(6)]  # noqa: E731
    ways = [(a, b) for a in faces("h") for b in faces("g") if len(set(look.both((a, b)))) == 1]
    assert len(ways) == 172
    choices, left, searches, start = choices_of(text, once=False), 0, 0, time.time()
    for a, b in ways:
        for fs in choices.values():
            for x, ls in sorted(fs, key=lambda f: (4, 0, 3, 2, 1).index(len(f[1]))):
                searches += 1
                if search(a | b, look.FIVE.replace(x, "") + "gh", ls) is False:
                    break
            else:
                left += 1
    return {"class": text, "ways": len(ways), "choices": len(ways) * len(choices), "left": left, "searches": searches,
            "seconds": round(time.time() - start, 1)}


def done(out, kind="classes"):
    return {r["class"]: r for p in sorted(out.glob(f"{kind}-*.jsonl")) for line in open(p) if line.endswith("\n") for r in [json.loads(line)]}


def report(out):
    todo = json.loads((out / "inventory.json").read_text())
    size = {t["class"]: t["patterns"] for t in todo}
    for kind, title in ("classes", "FACES, one by one"), ("whole", "WHOLE TABLES"):
        print(title)
        report_of(done(out, kind), size)


def report_of(have, size):
    rs = [have[t] for t in size if t in have]
    for name, pick in ("no choice left", lambda r: not r["left"]), ("some choice left", lambda r: r["left"]), ("stopped searches", lambda r: r["stopped"]):
        cs = [r["class"] for r in rs if pick(r)]
        print(f"{name}: {len(cs)} classes, {sum(size[c] for c in cs)} patterns")
    print(f"not done: {len(size) - len(rs)} classes; choices {sum(r['choices'] for r in rs)}, searches {sum(r['searches'] for r in rs)}, "
          f"{sum(r['seconds'] for r in rs):.0f} s")
    for r in rs:
        if r["left"]:
            print(" ", r["class"], size[r["class"]], "patterns,", len(r["left"]), "of", r["choices"], "choices, ways",
                  dict(Counter(w for w, *_ in r["left"])))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir", type=Path)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--list", action="store_true")
    g.add_argument("--shard")
    g.add_argument("--all-ways")
    g.add_argument("--class", dest="one")
    g.add_argument("--whole")
    g.add_argument("--control", action="store_true")
    g.add_argument("--report", action="store_true")
    a = ap.parse_args()
    a.dir.mkdir(parents=True, exist_ok=True)
    if a.list:
        (a.dir / "inventory.json").write_text(json.dumps(inventory(), indent=0))
    elif a.report:
        report(a.dir)
    elif a.all_ways:
        print(json.dumps(all_ways(a.all_ways)))
    elif a.one:
        r = run(a.one, Faces(a.dir, "control"))
        print(json.dumps({**r, "left": len(r["left"])}))
    elif a.control:
        control()
    else:
        kind = "whole" if a.whole else "classes"
        i, n = map(int, (a.whole or a.shard).split("/"))
        todo = [t["class"] for t in json.loads((a.dir / "inventory.json").read_text())][i::n]
        have = done(a.dir, kind)
        faces = None if a.whole else Faces(a.dir, str(i))
        with resumed(a.dir / f"{kind}-{i}.jsonl") as f:
            for text in todo:
                if text not in have:
                    r = whole(text) if a.whole else run(text, faces)
                    f.write(json.dumps(r) + "\n")
                    f.flush()
                    print(text, r["choices"], len(r["left"]), r["searches"], r["seconds"], flush=True)


if __name__ == "__main__":
    main()
