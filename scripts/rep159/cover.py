"""Prints the data of Cleap/Tests/REP159Cover.lean: `sets`, `firsts` and `hints`. The kernel checks what they claim.

Usage: python3 scripts/rep159/cover.py   (from the root of the repository; reads `joint` of step REP158 and `codes` of step REP159)"""
import re
from itertools import combinations, permutations


def body(path, name):
    text = open(path).read()
    return text[text.index(f"def {name} "):].split(":= [\n", 1)[1].split("]\n\n", 1)[0]


joint = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", body("Cleap/Tests/REP158Common.lean", "joint"))]
codes = [tuple(map(int, c.split(", "))) for c in re.findall(r"\[([0-5, ]+)\]", body("Cleap/Tests/REP159Cover.lean", "codes") + "]")]
assert len(joint) == 12 and len(codes) == 106


def number(a, m, b):
    return (a * 7 + m) * 7 + b


def middle(m):
    a, b = (x for x in range(3) if x != m)
    return 1 << number(a, m, b) | 1 << number(b, m, a)


def encode(s, ys):
    return tuple(next(m for m, a, b in ((x, y, z), (y, x, z), (z, x, y)) if s >> number(ys[a], ys[m], ys[b]) & 1)
                 for x, y, z in combinations(range(6), 3))


sets = [j | middle(m) for j in joint for m in range(3)]
firsts = [p for p in permutations(range(5)) if p[0] < p[4]]
hints = []
for s in sets:
    h = 0
    for i, p in enumerate(firsts):
        ways = [encode(s, (p[::-1] if k & 1 else p) + (5 if k < 2 else 6,)) for k in range(4)]
        k = next(k for k in range(4) if ways[k] in codes)
        h |= (4 * codes.index(ways[k]) + k) << (9 * i)
    hints.append(h)
for name, values in (("sets", map(hex, sets)), ("firsts", (str(list(p)) for p in firsts)), ("hints", map(hex, hints))):
    print(name, *values, sep="\n")
