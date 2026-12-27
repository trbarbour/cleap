"""Step REP93: all tables without repetitions for two and three fields, and the number of tails for each set of fields.

A second reading of `Cleap/Bridge/REP93Support.lean` that shares no code with it. It goes through all sets of tails, and
all surpluses of at most two lists. For each table it checks the recurrence, and then lists which nonempty lists of the
surplus can be absent. Run with `python3 scripts/rep93/tables.py`.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial


def words(fields: str) -> list[str]:
    return ["".join(p) for k in range(len(fields) + 1) for p in permutations(fields, k)]


def view(tails, fields: str) -> tuple:
    """The tails without each field, with multiplicity."""
    return tuple(tuple(sorted(w.replace(m, "") for w in tails)) for m in fields)


def recurrence(tails, extras, fields: str) -> bool:
    c, a = Counter(map(frozenset, tails)), Counter(map(frozenset, extras))
    return all(
        c[s] + c[s - {x}] == factorial(k - 1) + a[s] + a[s - {x}]
        for k in range(1, len(fields) + 1) for s in map(frozenset, combinations(fields, k)) for x in s)


def main() -> None:
    for fields in ("ab", "abc"):
        all_words = words(fields)
        wanted = defaultdict(list)
        for size in range(3):
            for extras in combinations_with_replacement(all_words, size):
                key = tuple(tuple(sorted(words(fields.replace(m, "")) + [r.replace(m, "") for r in extras]))
                            for m in fields)
                wanted[key].append(extras)
        found = 0
        absent = set()
        for bits in range(1 << len(all_words)):
            tails = [w for i, w in enumerate(all_words) if bits >> i & 1]
            for extras in wanted.get(view(tails, fields), ()):
                found += 1
                assert recurrence(tails, extras, fields), (tails, extras)
                assert extras.count("") <= 1 and not ("" in extras and any(len(r) == 1 for r in extras))
                assert all(r in tails for r in extras if len(r) == 1)
                if "" in extras:
                    assert "" in tails
                for r in extras:
                    if r and r not in tails:
                        absent.add(("" in tails, "" in extras, len(r)))
        # With the empty tail, and no empty list in the surplus, an absent list has three fields or more.
        assert all(k >= 3 for tail, extra, k in absent if tail and not extra)
        print(f"{len(fields)} fields, {found} pairs of a table and a surplus, the recurrence holds in all")
        for tail, extra, k in sorted(absent):
            print(f"  absent with {k} fields: empty tail {tail}, empty list in the surplus {extra}")
    # The formula says nothing about a set of tails that is no table.
    assert not recurrence(["", "ab", "bc"], [], "abc")
    print("ok")


main()
