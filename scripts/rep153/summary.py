#!/usr/bin/env python3
"""Step REP153: the numbers of the report, from the folder that plan.py filled. The runs of again.py and extra.py
are added if there are any.

    python3 scripts/rep153/summary.py OUT TABLES BEST

BEST is a file with the list of step REP142: python3 scripts/rep142/check.py --tails prints it.
"""
import json
import sys
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
from statistics import median

out, tables, best = map(Path, sys.argv[1:])
rows = [json.loads(line) for line in (out / "log").read_text().splitlines()]


def tails(name):
    return frozenset(w for w in (out / f"{name}.list").read_text().split() if w != "0")


def spread(values):
    v = sorted(values)
    return f"{len(v)} runs: shortest {v[:5]}, quarter {v[len(v) // 4]}, middle {median(v)}, longest {v[-1]}"


first, second, third, fourth = ([r for r in rows if r["stage"] == s] for s in (1, 2, 3, 4))
for way in ("fixed", "released", "half"):
    print("stage 1", way, spread(r["tails"] for r in first if r["way"] == way))
by = defaultdict(list)
for r in first:
    by[r["start"], r["way"]].append(r["tails"])
for way in ("released", "half"):
    pairs = [(min(by[s, way]), min(by[s, "fixed"])) for s, w in by if w == "fixed"]
    print(f"{way} against fixed, the best of each start: shorter {sum(a < b for a, b in pairs)}, same"
          f" {sum(a == b for a, b in pairs)}, longer {sum(a > b for a, b in pairs)}")
searched = [r for r in first + second if r["way"] == "fixed"]
print("fixed, step of the last improvement in millions:",
      dict(sorted(Counter(r["step"] // 1_000_000 for r in searched).items())))
starts = defaultdict(list)
for r in searched:
    starts[r["start"]].append(r["tails"])
for s in sorted({r["start"] for r in second}, key=lambda s: min(starts[s])):
    print("start", s, spread(starts[s]))
print("different lists after the search:", len({tails(r["name"]) for r in first + second}), "of", len(first + second))
if third:
    print("stage 3", spread(r["tails"] for r in third))
    base = {r["name"]: r["tails"] for r in rows}
    print("  shorter by", dict(sorted(Counter(base[r["base"]] - r["tails"] for r in third).items())))
    print("  starts of the 100", Counter(r["base"].split(".")[0] for r in third).most_common())
if fourth:
    print("stage 4", sorted((r["tails"], r["base"], r["seed"], r["end"]) for r in fourth))
def more(name):
    """The runs that again.py or extra.py wrote, if there are any."""
    file = out / name
    return [json.loads(line) for line in file.read_text().splitlines()] if file.is_file() else []


later = more("again") + more("extra")
rows += later
for number in (5, 6, 7, "extra", "exchange"):
    if values := [r["tails"] for r in later if r["stage"] == number]:
        print("stage", number, spread(values))
if later:
    ends = defaultdict(list)
    for r in rows:
        if r.get("way") == "fixed":
            ends[r["start"]].append(r["tails"])
    for s, v in sorted(ends.items(), key=lambda e: (-len(e[1]), min(e[1]))):
        print("start", s, spread(v))

known = frozenset(w for w in best.read_text().split() if w != "0")
FORMS = [{ord(a): b for a, b in zip("1234567", g)} for g in permutations("1234567")]


def common(t):
    """The most tails in common with step REP142's list, under other names for the fields and read either way."""
    back = frozenset(w[::-1] for w in t)
    return 1 + max(sum(w.translate(g) in known for w in u) for u in (t, back) for g in FORMS)


seen, top = set(), []
for r in sorted(rows, key=lambda r: (r["tails"], r["name"])):
    t = tails(r["name"])
    if t not in seen and len(top) < 13:
        seen.add(t)
        top.append((r["name"], t))
for name, t in top:
    print(name, len(t) + 1, "tails, in common with step REP142's list", len(t & known) + 1, "and under the best names",
          common(t))
for (a, s), (b, t) in combinations(top, 2):
    print("  in common:", a, b, len(s & t) + 1)
