#!/usr/bin/env python3
"""Step REP61: every tight table for two to four letters, by a search of its own.

A table is a set of words without repeated letters. It is tight if it has the empty word and if erasing any one letter
gives each word over the others exactly once. The program lists all of them, and checks for each what the theorems in
Cleap/Bridge/REP61Tight.lean say: words over a part of the letters, one direction for each pair, no cycle, the reversed
triple, and one normal form. It shares no code with Lean and proves nothing for more letters.

    python3 scripts/rep61/tight.py        # about a second
"""
from collections import Counter
from itertools import combinations, permutations


def words(letters):
    return ["".join(p) for n in range(len(letters) + 1) for p in permutations(letters, n)]


def tight(table, letters):
    return "" in table and all(Counter(w.replace(c, "") for w in table) == Counter(words(letters.replace(c, "")))
                               for c in letters)


def tables(letters, empty):
    """All tables with the property of the erased letters, with or without the empty word."""
    jobs = {w: {(c, w.replace(c, "")) for c in letters} for w in words(letters)}
    all_jobs = frozenset().union(*jobs.values())
    by_job = {j: [w for w in jobs if j in jobs[w]] for j in all_jobs}

    def go(open_jobs, chosen):
        if not open_jobs:
            yield frozenset(chosen)
            return
        fits = {j: [w for w in by_job[j] if jobs[w] <= open_jobs] for j in open_jobs}
        job = min(sorted(open_jobs), key=lambda j: len(fits[j]))
        for w in fits[job]:
            yield from go(open_jobs - jobs[w], chosen + [w])

    if empty:
        yield from go(all_jobs - jobs[""], [""])
    else:
        yield from (t for t in go(all_jobs, []) if "" not in t)


def part(table, letters):
    return {w for w in table if set(w) <= set(letters)}


def order(table, letters):
    """The letters in the order of the pairs. It fails if the pairs have a cycle."""
    before = {x: sum(y + x in table for y in letters if y != x) for x in letters}
    line = "".join(sorted(letters, key=before.get))
    assert all(x + y in table and y + x not in table for x, y in combinations(line, 2))
    return line


def main():
    for letters, count, bare in (("ab", 2, 1), ("abc", 6, 3), ("abcd", 72, 42)):
        found = list(tables(letters, True))
        assert len(set(found)) == len(found) == count
        normal = Counter()
        for t in found:
            assert tight(t, letters) and not any(len(w) == 1 for w in t)
            for k in range(1, len(letters) + 1):
                for some in combinations(letters, k):
                    assert tight(part(t, some), "".join(some))
            line = order(t, letters)
            assert all(z + y + x in t for x, y, z in combinations(line, 3))
            there = str.maketrans(line, letters)
            back = str.maketrans(letters, line)
            new = frozenset(w.translate(there) for w in t)
            assert tight(new, letters) and order(new, letters) == letters
            assert frozenset(w.translate(back) for w in new) == t
            normal[new] += 1
            # To erase a letter from every word is another thing.
            if len(letters) > 2:
                rest = letters[:-1]
                assert not tight({w.replace(letters[-1], "") for w in t}, rest)
        orders = len(list(permutations(letters)))
        assert set(normal.values()) == {orders}
        without = list(tables(letters, False))
        assert len(without) == bare
        print(f"{len(letters)} letters: {count} tight tables, {len(normal)} in normal form, each in {orders} orders; "
              f"{bare} more tables without the empty word")


if __name__ == "__main__":
    main()
