#!/usr/bin/env python3
"""Step CA28S: a model of its own of counted requests to searches from their beginning.

A search is a word: for each transition True (the answer) or False (none). Usage: check.py
"""
from itertools import product


def reply(word, k, w):
    """How many answers, whether the search is over, and the transitions made."""
    answers = made = 0
    while answers < k and made < w and made < len(word):
        answers += word[made]
        made += 1
    return answers, made == len(word), made


def apart(x, y, q):
    """The least number of transitions within q whose notes differ, or None."""
    for i in range(q + 1):
        if x[:i] != y[:i] or (len(x) <= i) != (len(y) <= i):
            return i
    return None


def firsts(x, y, probes, q):
    """The caller by answers: its result, and its probes of each side."""
    for k in range(1, probes + 1):
        a, b = reply(x, k, q), reply(y, k, q)
        if a != b:
            return min(a[2], b[2]), k
        if a[0] < k:
            return None, k
    return None, probes


def whole(word):
    """Is it the word of a search from its beginning? (CA27J)"""
    if len(word) == 1:
        return True
    if len(word) < 3 or word[0]:
        return False
    held = 2
    for answer in word[1:]:
        if held == 0:
            return False
        held += -1 if answer else 1
    return True


def steady(n):
    return (False,) + (True, False) * n


def changes(n, extra):
    base = steady(n)
    for i in range(n):
        word = list(base)
        word[2 * i + 1], word[2 * i + 2] = False, True
        yield tuple(word)
    yield base[:-1] + ((True,) if extra else (False, False))


def shown_changes(n_max):
    tried = 0
    for n in range(1, n_max + 1):
        base, q = steady(n), 2 * n + 1
        for extra in (True, False):
            all_changes = list(changes(n, extra))
            assert whole(base) and all(map(whole, all_changes)) and len(all_changes) == n + 1
            assert [apart(base, c, q) for c in all_changes] == [2 * i + 2 for i in range(n)] + [q]
            if not extra:
                assert all(sum(c) == n for c in all_changes)
            for k in range(q + 2):
                for w in range(q + 2):
                    r = reply(base, k, w)
                    # A quota above q may show the last change by its cost, and so one at most.
                    assert sum(reply(c, k, w) != r for c in all_changes) <= 1, (n, k, w)
                    tried += 1
    return tried


def callers(longest):
    words = [w for size in range(1, longest + 1) for w in product((False, True), repeat=size) if whole(w)]
    pairs = promised = 0
    for x in words:
        for y in words:
            for q in range(longest + 1):
                right = apart(x, y, q)
                found, probes = firsts(x, y, q + 1, q)
                n = sum(x[:q])
                assert found == right and probes <= n + 1
                pairs += 1
                if n == sum(y[:q]) and len(x) > q and len(y) > q:
                    found, probes = firsts(x, y, n, q)
                    assert found == right and probes <= n
                    promised += 1
    return pairs, promised


def main():
    n_max = 30
    print(f"n up to {n_max}: {shown_changes(n_max)} requests, each shows one change at most")
    pairs, promised = callers(7)
    print(f"{pairs} questions about two searches of up to 7 transitions: n + 1 probes find the answer")
    print(f"{promised} of them keep the promise that both go on and have n answers: n probes find it")
    x, y = steady(1), steady(1)[:-1] + (False, False)
    assert apart(x, y, 3) == 3 and firsts(x, y, 1, 3) == (None, 1) and sum(x) == sum(y) == 1
    print("one answer in both, and one of them goes on after 3: one probe of each side misses it")


main()
