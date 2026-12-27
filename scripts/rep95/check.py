#!/usr/bin/env python3
"""REP95: an independent count of the tables that lack the tail abc, for three to six fields.

Written from the definitions. It shares no code with the Lean search or with certificate.rs. Letters are fields, words are
tails. For each letter c and each word u without c, a table has one word that gives u when c is erased, and two if the
absent word gives u as well. The empty word is there.

1. All tables without abc for three, four and five letters, by the pairs of a, b and c. All three ways occur.
2. For six letters there is none. The pairs of d, e and f may be taken to run forwards, since they have an order. Of the
   ways for a, b and c, one is another one read backwards, so the word cab may be left out.
3. The tables in Cleap/Tests/REP95Three.lean, from the definitions.

    python3 scripts/rep95/check.py            # about half a minute
"""
import re
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path


def words(letters):
    return ["".join(p) for j in range(len(letters) + 1) for p in permutations(letters, j)]


def search(letters, absent, given, without, found):
    """All tables with the words `given`. Returns the number of steps."""
    cover = {w: [(c, w.replace(c, "")) for c in letters] for w in words(letters)}
    need = {d: 1 for ds in cover.values() for d in ds}
    for d in cover[absent]:
        need[d] = 2
    left = {d: set() for d in need}
    for w, ds in cover.items():
        for d in ds:
            left[d].add(w)
    log, chosen = [], []

    def drop(w):
        for d in cover[w]:
            if w in left[d]:
                left[d].discard(w)
                log.append((d, w))

    def take(w):
        chosen.append(w)
        drop(w)
        for d in cover[w]:
            need[d] -= 1
            log.append((d, None))
        for d in cover[w]:
            if need[d] == 0:
                for v in list(left[d]):
                    drop(v)
        return all(need[d] >= 0 for d in cover[w])

    def back(size, count):
        while len(log) > size:
            d, w = log.pop()
            if w is None:
                need[d] += 1
            else:
                left[d].add(w)
        del chosen[count:]

    def run():
        open_ = [d for d, n in need.items() if n]
        if not open_:
            found(sorted(chosen, key=lambda w: (len(w), w)))
            return 1
        d = min(open_, key=lambda d: len(left[d]) - need[d])
        steps, start, count = 1, len(log), len(chosen)
        for w in sorted(left[d]):
            if len(left[d]) < need[d]:
                break
            size = len(log)
            if take(w):
                steps += run()
            back(size, count)
            drop(w)  # the later branches are without w
        back(start, count)
        return steps

    for w in [absent, *without]:
        drop(w)
    assert all(take(w) for w in given)
    return run()


def is_table(table, letters, absent):
    if "" not in table or absent in table or len(set(table)) != len(table):
        return False
    for c in letters:
        got = Counter(w.replace(c, "") for w in table)
        want = Counter(words(letters.replace(c, "")) + [absent.replace(c, "")])
        if got != want:
            return False
    return True


def main():
    for letters, expected in (("abc", (1, 1, 1)), ("abcd", (2, 8, 8)), ("abcde", (32, 164, 164))):
        tables = []
        search(letters, "abc", [""], [], tables.append)
        assert all(is_table(t, letters, "abc") for t in tables)
        ways = Counter(tuple(w for w in t if w and set(w) <= set("abc")) for t in tables)
        for way, n in sorted(ways.items()):
            print(f"{len(letters)} letters, words of a, b, c: {' '.join(way)}: {n} tables")
        assert sorted(ways.values()) == sorted(expected)
    tables = []
    steps = search("abcdef", "abc", ["", "de", "df", "ef"], ["cab"], tables.append)
    print(f"6 letters: {len(tables)} tables, {steps} steps")
    assert not tables

    text = (Path(__file__).parents[2] / "Cleap/Tests/REP95Three.lean").read_text()
    for name, letters, absent in (("four", "abcdef", "abcd"), ("five", "abcdef", "abcde"), ("six", "abcdef", "abcdef"),
                                  ("five_cyclic", "abcde", "abc"), ("five_forward", "abcde", "abc")):
        body = re.search(rf"def {name} : List \(List Nat\) := \[(.*?)\]", text, re.S).group(1)
        table = ["".join(letters[int(c)] for c in n.strip()[1:]) for n in body.split(",")]
        assert is_table(table, letters, absent), name
        print(f"{name}: a table of {len(table)} words for {letters} without {absent}")


if __name__ == "__main__":
    sys.exit(main())
