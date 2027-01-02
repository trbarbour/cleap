#!/usr/bin/env python3
"""Step REP222: which classes with at most one common field have no table because of tables for six fields, without Lean.

    lake env lean scripts/rep186/tables.lean > /tmp/tables.txt
    python3 scripts/rep222/survey.py 0 21 < /tmp/tables.txt          # the classes with 0 to 20 choices, two minutes
    python3 scripts/rep222/survey.py 21 2000 < /tmp/tables.txt       # the others, half an hour

It needs `pip install python-sat`. For each choice of names and of faces that agree, with orders that fit the rules, and for each field
without a face, a solver looks for a table for the other six fields. "two" counts the choices that fall for a field that two lists lack,
"more" those that fall for a field that three or four lists lack, and "left" those that don't fall. Nothing in Lean relies on this.
"""
import sys
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep208"))
from common import Faces, classes, lengths, possible, rows  # noqa: E402

PROVED = {(3, 3, 7, 13, 13, 14, 15), (3, 3, 13, 13, 13, 14, 15), (3, 5, 7, 11, 14, 14, 15), (3, 5, 11, 11, 14, 14, 15),
          (3, 5, 11, 14, 14, 14, 15)}  # step REP208's group


def search(job):
    faces, c = job
    n = two = more = left = 0
    for p, known, chosen in faces.choices(c):
        r, falls = rows(p), set()
        for b in (b for b in range(7) if b not in chosen):
            lists = [(r[j], known.get(j)) for j in range(4) if not r[j] >> b & 1]
            if not possible(tuple(x for x in range(7) if x != b), lists, faces.known(chosen)):
                falls.add(len(lists) > 2)
        n, two, more, left = n + 1, two + (False in falls), more + (True in falls), left + (not falls)
    return c, n, two, more, left


def main():
    low, high = map(int, sys.argv[1:])
    lines = sys.stdin.readlines()
    some, size = classes(lines)
    faces = Faces(lines)
    some = {c for c in some if c.count(15) < 2 and min(lengths(c)) > 3}
    assert PROVED < some
    print("classes without a common field, with one:", *(sum(c.count(15) == t for c in some) for t in (0, 1)))
    some = sorted((n, c) for c in some - PROVED if low <= (n := sum(1 for _ in faces.choices(c))) < high)
    print("class, patterns, choices, two, more, left")
    with Pool() as pool:
        for c, *numbers in pool.imap_unordered(search, [(faces, c) for _, c in some]):
            print(c, size[c], *numbers, flush=True)


if __name__ == "__main__":
    main()
