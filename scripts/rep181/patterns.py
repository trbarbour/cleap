#!/usr/bin/env python3
"""Step REP181: all sets of four different masks over seven fields in which three fields or more collapse, by brute force.

A mask is a number under 128, a bit for each field. A field collapses if two of the masks differ just there. This looks at all
10,668,000 sets and uses nothing of the Lean proof. It takes a few seconds and prints
* how many fields collapse at most, and how many sets have three;
* the sizes of the four masks, for the sets in which each field is in some mask;
* whether four fields are the same in all four masks of each of these sets.
"""
from collections import Counter

ONE = {1 << g: g for g in range(7)}
label = [[ONE.get(a ^ b, -1) for b in range(128)] for a in range(128)]
size = [x.bit_count() for x in range(128)]
most, sets, sizes, constant, stars, last = 0, 0, Counter(), Counter(), 0, 0
for a in range(128):
    la = label[a]
    for b in range(a):
        lb, ab = label[b], la[b]
        for c in range(b):
            lc, s = label[c], {ab, la[c], lb[c]}
            for d in range(c):
                # three collapses need three edges with different labels: skip the sets that can't have them soon
                x, y, z = la[d], lb[d], lc[d]
                if x < 0 and y < 0 and z < 0:
                    continue
                labels = s | {x, y, z}
                labels.discard(-1)
                if len(labels) > most:
                    most = len(labels)
                if len(labels) < 3:
                    continue
                sets += 1
                union, meet = a | b | c | d, a & b & c & d
                constant[7 - (union ^ meet).bit_count()] += 1
                if union == 127:
                    sizes[tuple(sorted((size[a], size[b], size[c], size[d])))] += 1
                    degree = Counter()
                    for u, v in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
                        if label[u][v] >= 0:
                            degree[u] += 1
                            degree[v] += 1
                    if 3 in degree.values():
                        stars += 1
print(f"most fields that collapse: {most}")
print(f"sets with three: {sets}; fields that are the same in all four masks: {dict(constant)}")
print(f"each field in some mask: {sum(sizes.values())}, of these {stars} stars")
for k, n in sorted(sizes.items()):
    print("".join(map(str, k)), n)
