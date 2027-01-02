#!/usr/bin/env python3
"""Step CA38B: how many conditions on x up to b and y up to x can names say, alone or with up to three guards? Run by hand."""
from run import nameable

print("x up to | conditions | no guard | up to 1 | up to 2 | up to 3")
for b in range(5):
    pairs = (b + 1) * (b + 2) // 2
    levels = [set(nameable(b))]                          # bit sets of the pairs that are left
    for _ in range(3):
        levels.append(levels[-1] | {s & ~(1 << i) for s in levels[-1] for i in range(pairs)})
    print(" | ".join(f"{n:,}" for n in (b, 1 << pairs, *map(len, levels))))
