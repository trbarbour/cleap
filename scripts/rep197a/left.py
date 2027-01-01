#!/usr/bin/env python3
"""Step REP197A: the patterns of four absent lists that the join leaves, without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep197a/left.py      # half a minute

The filters are those of scripts/rep197/both.py, which prints its own counts first, and step REP196's star: a field that just three
lists lack, and these have the fields g, h, a and g, h, b and g, h, c. Nothing in Lean relies on this.
"""
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep197"))
import both  # noqa: E402
from counts import faced, rows  # noqa: E402


def starry(p):
    r = rows(p)
    for m in set(p):
        lists = [r[j] for j in range(4) if not m >> j & 1]
        if len(lists) == 3 and all(x.bit_count() == 3 for x in lists):
            shared = lists[0] & lists[1] & lists[2]
            if shared.bit_count() == 2 and len(set(lists)) == 3:
                return True
    return False


def free(p):
    """The pairs of lists that some field lacks alone and that have no rule: lengths and number of common fields."""
    r, out = rows(p), set()
    for m in set(p):
        miss = [r[j] for j in range(4) if not m >> j & 1]
        if len(miss) == 2:
            a, b = sorted(x.bit_count() for x in miss)
            key = a, b, (miss[0] & miss[1]).bit_count()
            if key not in both.RULES:
                out.add(key)
    return out


def table(name, classes, size, key):
    patterns, count = Counter(), Counter()
    for c in classes:
        patterns[key(c)] += size[c]
        count[key(c)] += 1
    print(name, {k: f"{patterns[k]} ({count[k]})" for k in sorted(count)})


def main():
    kept = {}
    show = both.show

    def keep(name, classes, size):
        kept[name] = set(classes), size
        show(name, classes, size)
    both.show = keep
    both.main()
    together, size = kept["together"]
    for name, classes in ("orders, no star", kept["orders"][0]), ("left", together):
        left = {c for c in classes if not starry(c)}
        show(name, left, size)
        table("  by the number of fields with a face:", left, size, lambda c: sum(map(faced, c)))
        table("  by the number of fields in all four lists:", left, size, lambda c: c.count(15))
        table("  by the number of pairs without a rule:", left, size, lambda c: len(free(c)))
    print("stars among REP186A's:", sum(size[c] for c in size if starry(c)))
    print("pairs without a rule:", sorted({k for c in left for k in free(c)}), sorted({k for c in size for k in free(c)}))


if __name__ == "__main__":
    main()
