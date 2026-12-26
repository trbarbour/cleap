#!/usr/bin/env python3
"""REP46: the candidate tails of REVIEW-LEAN-AFTER-726, read from the review and checked without Lean.

    python3 scripts/rep46/tails.py doc/REVIEW-LEAN-AFTER-726.md          check the table
    python3 scripts/rep46/tails.py doc/REVIEW-LEAN-AFTER-726.md --lean   print it for Cleap/Tests/REP46Five.lean

A tail t follows if, for every field m that is left, some word is t up to m, and some word has m in case t has it.
"""
import re
import sys
from itertools import combinations, permutations

LETTERS = "abcde"


def read(path):
    rows = re.findall(r"^\| (\d) \| ([a-e ]+|none) \|$", open(path, encoding="utf-8").read(), re.M)
    table = {int(k): [""] + ([] if ws == "none" else ws.split()) for k, ws in rows}
    assert sorted(table) == [0, 1, 2, 3, 4, 5]
    return table


def tails(fields):
    return ["".join(t) for n in range(len(fields) + 1) for t in permutations(fields, n)]


def failures(words, targets, fields):
    return [(t, m) for t in targets for m in fields
            if t.replace(m, "") not in {w.replace(m, "") for w in words} or m in t and not any(m in w for w in words)]


def low(k):
    """The least number of words: the empty one, and one for each nonempty list without repetitions over k - 1 fields."""
    return [1, 2][k] if k < 2 else len(tails(LETTERS[:k - 1]))


def main():
    table = read(sys.argv[1])
    if "--lean" in sys.argv:
        for k, words in table.items():
            row = ", ".join("[" + ", ".join(w) + "]" for w in words)
            lines, line = [], "  |"
            for part in f"{k} => [{row}]".split(" "):
                if len(line) + 1 + len(part) > 118:
                    lines.append(line)
                    line = "   "
                line += " " + part
            print("\n".join(lines + [line]))
        return
    for k, words in table.items():
        fields = LETTERS[:k]
        assert all(set(w) <= set(fields) and len(set(w)) == len(w) for w in words) and len(set(words)) == len(words)
        full = tails(fields)
        targets = [t for t in full if len(t) <= 1 or len(t) < k]
        assert not failures(words, full, fields) and len(words) == low(k)
        for w in words[1:]:
            assert failures([v for v in words if v != w], targets, fields), w
        print(f"{k} left: {len(words)} tails, {len(targets)} targets, all follow; without any one some don't")
    for n in range(6):
        sizes = [len(table[n - len(g)]) for j in range(n + 1) for g in combinations(range(n), j)]
        print(f"{n} fields: {sum(sizes)} orders")


main()
