#!/usr/bin/env python3
"""Step REP186: searches the lessons of Cleap/Tests/REP186Data.lean again.

    rustc --edition 2021 -O -C target-cpu=native -o /tmp/search scripts/rep186/search.rs
    lake env lean scripts/rep186/tables.lean | python3 scripts/rep186/lessons.py /tmp/search [FROM [TO [MOST [TRIES [FIRST]]]]]

For the lessons from number FROM to before TO it takes the words that all their choices of faces have, and searches with these. It
prints how many steps and known words the data has, and how many were found. Which choices to take together, and by which letters to split
the lists, was found by trial, with several settings of the search; so the data has some shorter certificates than one run finds.
Nothing in Lean relies on this: the kernel checks the data.
"""
import re, subprocess, sys
from itertools import permutations

from counts import joins, raised as faces_of, read_tables, words

DATA = "Cleap/Tests/REP186Data.lean"


SIX, SEVEN = words(6), words(7)
NUMBER = {6: {w: i for i, w in enumerate(SIX)}, 7: {w: i for i, w in enumerate(SEVEN)}}


def read(bits, ns):
    out = []
    for n in ns:
        s = bin(n)[3:]  # without the leading 1
        out += [int(s[i:i + bits], 2) for i in range(0, len(s), bits)]
    return out


def digits(n):
    out = []
    while n:
        out.insert(0, n % 8 - 1)
        n //= 8
    return tuple(out)


def raised(a, w): return tuple(x + (x >= a) for x in w)
def lowered(a, w): return tuple(x - (x > a) for x in w)


def lessons():
    for text in re.findall("⟨(.*?)⟩", open(DATA, encoding="utf-8").read(), re.S):
        yield eval("(" + text + ")", {"__builtins__": {}})


def choices():
    """(the field without a face, the lists, the words) of all choices of six faces."""
    tables = read_tables(sys.stdin)
    faces = [faces_of(tables, a) for a in range(7)]
    for fields, lists, choice in joins(tables, [6]):
        yield next(a for a in range(7) if a not in fields), lists, frozenset().union(*(faces[a][i][1] for a, i in choice.items()))


def problem(lesson, tables):
    """The letters, the line for the search, and the number of known words. A lesson that says nothing of the lists with `gap` needs only
    the words without it."""
    absent, gap, count, alone, letters, place, known, _ = lesson
    lists = {digits(n) for n in absent}
    have = {raised(a, SIX[n]) for a in range(7) for n in read(11, known[a])}
    served = [ws for t, ls, ws in tables if have <= ws and (t == gap or gap == 7 or len(absent) == 4)
              and lists == {w for w in ls if not alone or gap not in w}]
    all_ = frozenset.intersection(*served) if served else have
    missing = [next(a for a in range(8) if a == 7 or a != gap and a not in w) for w in SEVEN]
    short = list(permutations(x for x in range(7) if x != gap))
    open_ = [[w for w in short if w[place] == e] for e in letters] or [short] * count
    k = 7
    if alone:
        k = 6
        all_, lists = ({lowered(gap, w) for w in ws if gap not in w} for ws in (all_, lists))
        open_ = [[lowered(gap, w) for w in ws] for ws in open_]
    else:
        open_ += [list(permutations(range(7)))] * (4 - len(lists) - count)
    number = NUMBER[k]
    known = sorted(map(number.get, all_), key=lambda n: (missing[n] if k == 7 else 0, n))
    line = " ".join(map(str, known)) + "|" + ";".join(" ".join(str(number[w]) for w in ws) for ws in [[w] for w in sorted(lists)] + open_)
    return k, line + ("" if alone or not count or gap == 7 else f"|{gap}"), len(have), len(served)


def main():
    search, first, last, most, tries, setting = (sys.argv[1:] + ["0", "154", "3000", "4", "0"][len(sys.argv) - 2:])[:6]
    tables = list(choices())
    for i, lesson in list(enumerate(lessons()))[int(first):int(last)]:
        k, line, have, served = problem(lesson, tables)
        out = subprocess.run([search, str(k), most, tries, "1", setting], input=line, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, check=True).stdout
        found = "|" in out and [len(x.split()) for x in out.split(":")[1].split("|")]
        print(f"lesson {i}, for {served} choices: {len(read(14, lesson[-1]))} steps from {have} words;",
              f"found {found[1]} from {found[0]}" if found else "none found", flush=True)


if __name__ == "__main__":
    main()
