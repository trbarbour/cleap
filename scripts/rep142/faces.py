#!/usr/bin/env python3
"""Step REP142: which tight tables for six fields fit together as faces of a set of tails for seven fields.

The six normal tight tables for six fields are those of step REP62 (in DIR/s_six0 to DIR/s_six5, one tail a word, the
fields from 1). A *face* (m, b) is table b on the seven fields without m, in their order. Two faces fit together if they have the
same tails without both fields. Then the tails of all faces can be frozen, and each demand inside a face is served once.
At most four faces fit (step REP94).

    python3 scripts/rep142/faces.py DIR     the sets of faces that fit together, one of each and its mirror image
"""
import sys
from itertools import combinations, product

FIELDS = 7


def tables(folder):
    return [[()] + [tuple(int(c) - 1 for c in w) for w in open(f"{folder}/s_six{b}").read().split()] for b in range(6)]


def face(table, m):
    return frozenset(tuple(x + (x >= m) for x in w) for w in table)


def mirror(tails):
    return frozenset(tuple(FIELDS - 1 - x for x in reversed(w)) for w in tails)


def fits(f, m, g, n):
    return {w for w in f if n not in w} == {w for w in g if m not in w}


def families(folder):
    """All sets of faces that fit together, as tuples of (m, b)."""
    six = tables(folder)
    faces = {(m, b): face(six[b], m) for m in range(FIELDS) for b in range(6)}
    ok = {(x, y) for x, y in combinations(faces, 2) if x[0] != y[0] and fits(faces[x], x[0], faces[y], y[0])}
    out = [((x,), faces[x]) for x in faces]
    level = out
    while level:
        level = [(fs + (x,), tails | faces[x]) for fs, tails in level for x in faces
                 if x > fs[-1] and all((y, x) in ok for y in fs)]
        out = out + level
    return out


if __name__ == "__main__":
    out = families(sys.argv[1])
    images = {tails: fs for fs, tails in out}
    seen = set()
    for fs, tails in out:
        other = images[mirror(tails)]
        if other in seen:
            continue
        seen.add(fs)
        print(len(fs), len(tails), "symmetric" if other == fs else "", " ".join(f"{m}{b}" for m, b in fs))
