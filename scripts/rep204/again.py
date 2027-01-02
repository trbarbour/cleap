#!/usr/bin/env python3
"""Step REP204: a second look at run.py's answers, by another encoding, another solver and plain counting. Outside Lean.

    python3 scripts/rep204/again.py DIR --tables       every face that run.py found, checked by counting, without a solver
    python3 scripts/rep204/again.py DIR --sample 3     three choices of each class that `run.py --whole` has done, searched again
    python3 scripts/rep204/again.py DIR --sample 3 0/4 one of four parts of that
    python3 scripts/rep204/again.py DIR --left         the choices that pass every face alone, searched again as a whole

Only the known tails (step REP196's ways) and the names of the lists are shared with run.py.
"""
import json
import random
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

sys.dont_write_bytecode = True
import run  # noqa: E402

look = run.look


def dropped(w):
    """What a list becomes without one of its fields: step by step, with the field."""
    return ((x, w.replace(x, "")) for x in w)


def views(fields, w):
    """Each pair of a field and an order of some others that the tail serves: the field is absent from it, or taken out of it."""
    yield from ((x, w) for x in fields if x not in w)
    yield from dropped(w)


def fault(fields, lists, known, tails):
    """Plain counting. None if the tails agree with the known ones and there are absent lists, in some orders, that fill up every count."""
    if len(set(tails)) != len(tails) or "" not in tails:
        return "not a set with the empty tail"
    if {w for w in tails if "g" not in w or "h" not in w} != {w for w in known if set(w) <= set(fields)}:
        return "not the known tails"
    count = Counter(v for w in tails for v in views(fields, w))
    every = [(x, "".join(u)) for x in fields for k in range(len(fields)) for u in permutations(fields.replace(x, ""), k)]
    if any(count[v] < 1 for v in every):
        return "a demand without a tail"
    over = Counter({v: count[v] - 1 for v in every if count[v] > 1})

    def fill(over, lists):
        if not lists:
            return not +over
        for p in permutations(lists[0]):
            w = "".join(p)
            need = Counter(views(fields, w))
            if w not in tails and all(over[v] >= n for v, n in need.items()) and fill(over - need, lists[1:]):
                return True
        return False
    return None if fill(over, list(lists)) else "no absent lists fill up the counts"


def exists(fields, lists, known):
    """Whether there is a table, by totals: at each demand, tails minus absent lists is one."""
    names = ["".join(p) for k in range(len(fields), -1, -1) for p in permutations(reversed(fields), k)]
    var = {w: i for i, w in enumerate(names, 1)}
    top, at, clauses = len(names), {}, [[var[""]]]
    for w in names:
        for v in views(fields, w):
            at.setdefault(v, ([], []))[0].append(var[w])
        if "g" not in w or "h" not in w:
            clauses.append([var[w] if w in known else -var[w]])
    for fs in lists:
        mine = []
        for p in permutations(fs):
            top += 1
            w = "".join(p)
            mine.append(top)
            clauses.append([-top, -var[w]])
            for v in views(fields, w):
                at[v][1].append(top)
        one = CardEnc.equals(lits=mine, bound=1, top_id=top, encoding=EncType.seqcounter)
        clauses += one.clauses
        top = max(top, one.nv)
    for plus, minus in at.values():
        c = CardEnc.equals(lits=plus + [-m for m in minus], bound=1 + len(minus), top_id=top, encoding=EncType.seqcounter)
        clauses += c.clauses
        top = max(top, c.nv)
    with Cadical195(bootstrap_with=clauses) as s:
        return [w for w, v in zip(names, s.get_model()) if v > 0] if s.solve() else None


def control():
    """A table for six fields is found and passes the count. With a tail less, other lists, or a known tail less it doesn't."""
    fields, lists = "0123gh", ("012gh", "3gh", "3gh")
    known = run.search_any(fields, lists)
    table = exists(fields, lists, known)
    assert table and fault(fields, lists, known, table) is None
    assert fault(fields, lists, known, [w for w in table if w != table[0]])
    assert fault(fields, ("012gh", "3gh", "2gh"), known, table)
    assert exists(fields, lists, known - {max(known)}) is None


def main():
    out, what = Path(sys.argv[1]), sys.argv[2]
    ways = look.ways()
    if what == "--tables":
        n = bad = 0
        for path in sorted(out.glob("faces-*.jsonl")):
            for line in open(path):
                if line.endswith("\n"):
                    way, x, lists, answer, *_ = json.loads(line)
                    if isinstance(answer, str):
                        n += 1
                        tails = answer.split(" ") if answer.startswith(" ") else ["", *answer.split(" ")]
                        why = fault(look.FIVE.replace(x, "") + "gh", lists, ways[way][0] | ways[way][1], tails)
                        bad += why is not None
                        if why:
                            print(way, x, lists, why)
        print(f"{n} faces checked, {bad} wrong")
    elif what == "--sample":
        control()
        i, parts = map(int, (sys.argv[4] if len(sys.argv) > 4 else "0/1").split("/"))
        n = 0
        for text, r in sorted(run.done(out, "whole").items())[i::parts]:
            pick = random.Random("204 " + text)  # the same choices in any part
            left = {(w, tuple(ls)) for w, ls, _ in r["left"]}
            for lists in pick.sample(sorted(run.choices_of(text)), int(sys.argv[3])):
                w = pick.randrange(len(ways))
                n += 1
                assert (exists(look.FIVE + "gh", lists, ways[w][0] | ways[w][1]) is not None) == ((w, lists) in left), (text, w, lists)
        print(f"{n} choices searched again, the same answers")
    elif what == "--left":
        for text, r in sorted(run.done(out).items()):
            for w, lists in r["left"]:
                print(text, w, lists, "a table" if exists(look.FIVE + "gh", lists, ways[w][0] | ways[w][1]) else "no table")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
