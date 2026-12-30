#!/usr/bin/env python3
"""Step REP182: which masks a repeated one leaves, counted without Lean and from the first conditions only.

    python3 scripts/rep182/masks.py      # about three seconds

A mask says which of seven fields a word has, as a number of seven bits. `d` is there twice, `s` and `t` once. Three questions that
contradict each other use six fields of `d` at most, and `d` is equal to `s` or `t` without any other field. This goes through all
masks with that, and only then looks which shape they have. Nothing in Lean relies on this.
"""
from collections import Counter

ALL = 127


def one(m):
    return m != 0 and m & (m - 1) == 0


def size(m):
    return bin(m).count("1")


def main():
    for limit in (4, 5):
        shapes, sizes, other = set(), Counter(), 0
        for d in range(128):
            for s in range(128):
                for t in range(128):
                    if len({d, s, t}) < 3 or size(d & s & t) > limit:
                        continue
                    # fields without which `d` is equal to one of the others
                    bad = (d ^ s if one(d ^ s) else 0) | (d ^ t if one(d ^ t) else 0)
                    # the other fields are in the questions, so `d` has them, and there are six of them at most
                    if bad == 0 or (ALL & ~bad) & ~d:
                        continue
                    for g, x, w in ((d ^ s, s, t), (d ^ t, t, s)):
                        if one(g) and {d, x} == {ALL, ALL & ~g} and size(ALL & ~g & ~w) >= 2:
                            shapes.add((d == ALL, g, w))
                            break
                    else:
                        other += 1
        print(f"at most {limit} fields in all masks: {len(shapes)} of the shape, {other} triples (d, s, t) of none")
        for full in (True, False):
            for f, g, w in shapes:
                if f == full:
                    sizes[full, size(w)] += 1
            row = [sizes[full, k] for k in range(8)]
            print(f"  repeated mask {'full       ' if full else 'without one'} {sum(row)}, by the size of the fourth {row}")


if __name__ == "__main__":
    main()
