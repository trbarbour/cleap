#!/usr/bin/env python3
"""Step CA27J: a model of its own of CA11J's search by rounds, from the beginning of a search.

A word has one letter for each transition: the answer, or `_` for none. All trees with few
choices are searched, with every first limit that matters. Usage: check.py [choices]
"""
import sys
from collections import defaultdict

FAIL = "f"
CHOICES = int(sys.argv[1]) if len(sys.argv) > 1 else 4


def trees(choices, keys, leaves):
    """All trees with so many choices and keys below `keys`."""
    if choices == 0:
        yield from leaves
        return
    for left in range(choices):
        for a in trees(left, keys, leaves):
            for b in trees(choices - 1 - left, keys, leaves):
                for key in range(keys):
                    yield (key, a, b)


def word(first, tree):
    now, later, out = [(first, {}, tree)], [], []
    while now or later:
        if not now:
            for path, (key, left, right) in later:
                now += [(0, {**path, key: 0}, left), (0, {**path, key: 1}, right)]
            later = []
            out.append("_")
            continue
        fuel, path, t = now.pop(0)
        if isinstance(t, str):
            out.append("_" if t == FAIL else t)
            continue
        out.append("_")
        key, left, right = t
        if key in path:
            now.insert(0, (fuel, path, right if path[key] else left))
        elif fuel == 0:
            later.append((path, t))
        else:
            now[:0] = [(fuel - 1, {**path, key: 0}, left), (fuel - 1, {**path, key: 1}, right)]
    return "".join(out)


def allowed(w):
    """What CA27J proves of the whole word of a search from its beginning."""
    if len(w) == 1:
        return True
    held = 1
    for letter in w:
        if held == 0:
            return False
        held += 1 if letter == "_" else -1
    return len(w) >= 3


def page(w, k, quota):
    found = made = 0
    while found < k and made < min(quota, len(w)):
        found += w[made] != "_"
        made += 1
    return w[:made].replace("_", ""), made == len(w)


def cost(w, k, quota):
    found = made = 0
    while found < k and made < min(quota, len(w)):
        found += w[made] != "_"
        made += 1
    return made


def wanted_words(longest):
    return {w for n in range(1, longest + 1) for w in letters(n) if allowed(w)}


def place(w, u, q):
    """The least budget up to q that shows a difference."""
    return next((b for b in range(q + 1) if page(w, b, b) != page(u, b, b)), None)


def by_fresh(w, u, q):
    """The caller of CA27J.Pages, and its number of probes of each search."""
    if q == 0:
        return None, 0
    if q == 1:
        return (1 if page(w, 1, 1) != page(u, 1, 1) else None), 1
    a, b = page(w, 2, 2), page(u, 2, 2)
    if a != b:
        return (1 if a[1] or b[1] else 2), 1
    for i in range(3, q + 1):
        if page(w, i, i) != page(u, i, i):
            return i, i - 1
    return None, q - 1


def main():
    words = defaultdict(set)
    searched = 0
    for choices in range(CHOICES + 1):
        for t in trees(choices, min(3, max(choices, 1)), (FAIL, "7")):
            for first in range(choices + 1):
                words[first if first == 0 else 1].add(word(first, t))
                searched += 1
    all_words = words[0] | words[1]
    assert all(allowed(w) for w in all_words)
    # Every allowed word that is short enough is met.
    longest = CHOICES + 1
    wanted = wanted_words(longest)
    assert wanted <= all_words, sorted(wanted - all_words)[:5]
    print(f"{searched} searches, {len(all_words)} words, all allowed; all {len(wanted)} allowed words up to {longest} letters are met")

    for name, some in (("any first limit", all_words), ("first limit 0", words[0])):
        short = sorted(w for w in some if len(w) <= 8)
        alone, pairs, asked = defaultdict(int), 0, 0
        for w in short:
            for u in short:
                if w >= u:
                    continue
                pairs += 1
                budgets = [b for b in range(10) if page(w, b, b) != page(u, b, b)]
                if len(budgets) == 1:
                    alone[budgets[0]] += 1
                for q in range(10):
                    got, probes = by_fresh(w, u, q)
                    assert got == place(w, u, q), (w, u, q)
                    assert probes <= max(q - 1, min(q, 1))
                    asked += 1
        print(f"{name}: {pairs} pairs; one budget only: {dict(sorted(alone.items()))}; the caller was right {asked} times")

    # Which requests show a pair, with and without the cost.
    tried = 0
    for u in sorted(wanted_words(8)):
        for i in range(len(u) - 1):
            if u[i:i + 2] != "7_":
                continue
            w, p, r = u[:i] + "_7" + u[i + 2:], u[:i], u[i + 2:]
            a = p.count("7")
            for k in range(11):
                for quota in range(11):
                    at, late = quota == i + 1 and k > a, quota >= i + 2 and k == a + 1
                    x, y = page(u, k, quota), page(w, k, quota)
                    assert (x != y) == (at or late and not r), (u, w, k, quota)
                    assert ((x, cost(u, k, quota)) != (y, cost(w, k, quota))) == (at or late), (u, w, k, quota)
                    tried += 1
    print(f"{tried} requests to pairs show just what is proved")

    # The hard searches: q - 1 variants of one word, each shown by one quota only.
    for q in range(2, 10):
        rest = ("_7" * q)[: q + 1]
        base = "_" + rest
        shown = set()
        for i in range(q - 1):
            other = "_" + rest[:i] + rest[i + 1] + rest[i] + rest[i + 2:]
            assert allowed(base) and allowed(other)
            quotas = {w for w in range(q + 5) for k in range(q + 5) if page(base, k, w) != page(other, k, w)}
            assert quotas == {i + 2}
            shown |= quotas
        assert len(shown) == q - 1
    print("the hard searches need q - 1 pages for q = 2 to 9")


def letters(n):
    return [""] if n == 0 else [w + x for w in letters(n - 1) for x in "_7"]


main()
