#!/usr/bin/env python3
"""Step CA27T: a model of its own of the two callers, tried on every search of up to L transitions.

A search is a string with 1 for a transition with an answer. A probe asks for k answers
within a quota and tells how many came. Usage: check.py [largest L]
"""
import sys
from collections import Counter
from itertools import product


def ceil_log2(n):
    return (n - 1).bit_length()


class Probe:
    def __init__(self, bits, k):
        self.bits, self.k, self.quotas, self.made = bits, k, [], 0

    def __call__(self, quota):
        self.quotas.append(quota)
        came = 0
        for b in self.bits[:quota]:
            if came == self.k:
                break
            self.made += 1
            came += b
        return came


def halve(probe, k, lo, w):
    while w > 1:
        half = w // 2
        if probe(lo + half) >= k:
            w = half
        else:
            lo, w = lo + half, w - half
    return lo + w


def balanced(probe, k, length):
    if k == 0:
        return 0
    if k > length:
        return None
    e = halve(probe, k, k - 1, length - k + 2)
    return e if e <= length else None


def absent_first(probe, k, length):
    if k == 0:
        return 0
    if probe(length) < k:
        return None
    return halve(probe, k, k - 1, length - k + 1)


def place(bits, k):
    came = 0
    for i, b in enumerate(bits, 1):
        came += b
        if came == k:
            return i
    return None


def main():
    most = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    asked, work = 0, Counter()
    for length in range(1, most + 1):
        for k in range(1, length + 1):
            worst = {balanced: 0, absent_first: 0}
            for bits in product((0, 1), repeat=length):
                e = place(bits, k)
                for caller in worst:
                    p = Probe(bits, k)
                    assert caller(p, k, length) == e, (bits, k)
                    assert all(q <= length for q in p.quotas)
                    assert p.made <= len(p.quotas) * (e or length)
                    worst[caller] = max(worst[caller], len(p.quotas))
                    if e is None and caller is absent_first:
                        assert p.quotas == [length]
                    work[caller.__name__, "found" if e else "absent"] += p.made
                asked += 1
            assert worst[balanced] == ceil_log2(length - k + 2), (length, k)
            assert worst[absent_first] == 1 + ceil_log2(length - k + 1), (length, k)
    print(f"{asked} questions up to L = {most}: both callers right, and the largest numbers of probes are the two logarithms")
    for name, total in sorted(work.items()):
        print(f"  transitions, {' '.join(name)}: {total}")
    for caller in (balanced, absent_first):
        row = []
        for c in range(8):
            p = Probe([int(i == c) for i in range(8)], 1)
            row.append((caller(p, 1, 7), len(p.quotas), p.made))
        print(f"  L = 7, k = 1, {caller.__name__}: {row}")


main()
