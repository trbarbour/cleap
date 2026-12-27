#!/usr/bin/env python3
"""Step REP72: count the tables with bijective deletions and without the empty word, by a search of its own.

    python3 scripts/rep72/tables.py             # the counts for three to five letters, and the arrangements (3 s)
    python3 scripts/rep72/tables.py --modules   # the certificates in the modules are those of certificate.rs (3 min, rustc)

A table is a set of words with different letters. Whichever letter is taken out of all of them, each word over the other
letters comes out exactly once. Nothing in Lean relies on this. It shares no code with the search in Lean.
"""

import itertools
import pathlib
import subprocess
import sys
import tempfile
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parents[2]


def tables(letters):
    """All tables without the empty word: choose the open demand with the fewest words, try each."""
    words = ["".join(p) for k in range(1, len(letters) + 1) for p in itertools.permutations(letters, k)]
    demands = {w: [(m, w.replace(m, "")) for m in letters] for w in words}
    serve = {}
    for w in words:
        for d in demands[w]:
            serve.setdefault(d, set()).add(w)

    def go(left, table):
        if not left:
            yield frozenset(table)
            return
        d = min(left, key=lambda d: (len(left[d]), d))
        for w in sorted(left[d]):
            gone = {v for e in demands[w] for v in left[e]}
            served = set(demands[w])
            yield from go({e: vs - gone for e, vs in left.items() if e not in served}, table + [w])

    return list(go(serve, []))


def is_table(letters, table):
    """The definition, with nothing from the search."""
    for m in letters:
        rest = letters.replace(m, "")
        every = sorted("".join(p) for k in range(len(rest) + 1) for p in itertools.permutations(rest, k))
        if sorted(w.replace(m, "") for w in table) != every:
            return False
    return True


def arrangement(letters, table):
    """The middle letter of each triple, in alphabetic order."""
    middle = {frozenset(w): w[1] for w in table if len(w) == 3}
    return "".join(middle[frozenset(t)] for t in itertools.combinations(letters, 3))


def names(letters, middles):
    """The arrangements that an arrangement becomes under all names of the letters."""
    triples = list(itertools.combinations(letters, 3))
    found = set()
    for p in itertools.permutations(letters):
        to = dict(zip(letters, p))
        middle = {frozenset(to[c] for c in t): to[m] for t, m in zip(triples, middles)}
        found.add("".join(middle[frozenset(t)] for t in triples))
    return found


# The arrangements and counts of `five` in Cleap/Tests/REP72Small.lean.
FIVE = [("aaaaaabbbc", 60, 32), ("aaaaaabced", 30, 8), ("aaaaaabcde", 15, 184), ("aabacededd", 60, 10),
        ("aabacdbeee", 30, 114), ("abedcacbde", 6, 68)]


def counts():
    for n, expected in (3, 3), (4, 42), (5, 9348):
        letters = "abcde"[:n]
        found = tables(letters)
        assert len(found) == len(set(found)) == expected
        assert all(is_table(letters, t) for t in found)
        print(f"{n} letters: {expected} tables, each checked again")
    by = Counter(arrangement(letters, t) for t in found)
    assert len(by) == 201
    seen = set()
    for middles, orbit, count in FIVE:
        images = names(letters, middles)
        assert len(images) == orbit and not images & seen and {by[i] for i in images} == {count}
        seen |= images
        print(f"arrangement {middles}: {orbit} names, {count} tables each")
    assert seen == set(by)
    print("these are all 201 arrangements, and 9,348 tables")


def squeeze(text):
    return "".join(text.split())


def modules():
    with tempfile.TemporaryDirectory() as folder:
        program = f"{folder}/certificate"
        subprocess.run(["rustc", "-O", "-o", program, ROOT / "scripts/rep72/certificate.rs"], check=True)

        def output(*args):
            return subprocess.run([program, *args], check=True, capture_output=True, text=True).stdout

        for module, args in ("Six", ["six"]), ("Seven", ["seven"]):
            assert squeeze(output(*args)) in squeeze((ROOT / f"Cleap/Tests/REP72{module}.lean").read_text()), module
            print(f"REP72{module}: the items are those of the program")
        small = squeeze((ROOT / "Cleap/Tests/REP72Small.lean").read_text())
        cases = [("3", "3", ""), ("4", "4", ""), ("5", "3", "")] + [("5", "5", middles) for middles, _, _ in FIVE]
        for case in cases:
            text = squeeze(output("tables", *case))
            assert text.split("cert:=")[1].split("],uses")[0] in small, case
        print("REP72Small: the certificates are those of the program")


if __name__ == "__main__":
    if sys.argv[1:] == ["--modules"]:
        modules()
    elif not sys.argv[1:]:
        counts()
    else:
        sys.exit(__doc__)
