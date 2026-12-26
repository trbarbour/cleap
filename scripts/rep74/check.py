#!/usr/bin/env python3
"""REP74: a second, independent count for tables of tails in which one tail is absent.

Written from the definitions, without the programs of other steps. It shares no code with the Lean search in
Cleap/Bridge/REP74Find.lean. Letters are fields, words are tails. A tight table has, for each letter c and each word u
without c, exactly one word that gives u when c is erased. If the word w is absent, there are two for u = w without c.

1. All normal tight tables for three to six letters, by search. The six for six letters are compared with those that Lean
   makes from `seeds`.
2. All ways in which the tables without one letter of w fit together, for w with three to seven letters, ordered and with
   the middle letter's face reversed.
3. For each of them and each order of w a search for the missing words.
4. Small tables without a word do exist: how many, for three and four letters.

    python3 scripts/rep74/check.py            # about half a minute on four cores
"""
import json
import sys
from itertools import combinations, permutations
from multiprocessing import Pool
from pathlib import Path

LETTERS = "abcdefg"


class Search:
    """Exact cover with quotas: `need[d]` more words for the demand `d`, `live[d]` those that are left."""

    def __init__(self, letters, words, absent=None):
        self.cov = {w: [(c, w.replace(c, "")) for c in letters] for w in words}
        self.need, self.live = {}, {}
        for w in words:
            for d in self.cov[w]:
                self.need[d] = 1
                self.live.setdefault(d, set()).add(w)
        if absent is not None:
            for d in self.cov[absent]:
                self.need[d] = 2
        self.trail = []
        self.chosen = []
        if absent is not None:
            self.drop(absent)

    def drop(self, w):
        for d in self.cov[w]:
            if w in self.live[d]:
                self.live[d].discard(w)
                self.trail.append((d, w))

    def take(self, w):
        """Choose `w`. False if a demand has more words than it may have."""
        self.chosen.append(w)
        self.drop(w)
        good = True
        for d in self.cov[w]:
            self.need[d] -= 1
            self.trail.append((d, None))
            good = good and self.need[d] >= 0
        for d in self.cov[w]:
            if self.need[d] == 0:
                for r in list(self.live[d]):
                    self.drop(r)
        return good

    def undo(self, k, n):
        while len(self.trail) > k:
            d, w = self.trail.pop()
            if w is None:
                self.need[d] += 1
            else:
                self.live[d].add(w)
        del self.chosen[n:]

    def run(self, found):
        """The number of nodes of the search. `found` gets each solution."""
        best, slack = None, 99
        for d, n in self.need.items():
            if n and len(self.live[d]) - n < slack:
                best, slack = d, len(self.live[d]) - n
                if slack < 0:
                    return 1
        if best is None:
            found(frozenset(self.chosen))
            return 1
        nodes, start = 1, len(self.trail)
        for w in sorted(self.live[best]):
            if len(self.live[best]) < self.need[best]:
                break
            k, n = len(self.trail), len(self.chosen)
            if self.take(w):
                nodes += self.run(found)
            self.undo(k, n)
            self.drop(w)  # the later branches are without w
        self.undo(start, len(self.chosen))
        return nodes


def words(letters):
    return ["".join(p) for j in range(len(letters) + 1) for p in permutations(letters, j)]


def normal_tables(n):
    """All tight tables for the first `n` letters in which each pair runs forwards."""
    letters = LETTERS[:n]
    if n == 2:
        return [frozenset(["", "ab"])]
    out, new = [], letters[-1]
    for small in normal_tables(n - 1):
        s = Search(letters, words(letters))
        for w in words(letters):
            if new not in w and w not in small:
                s.drop(w)
        if all(s.take(w) for w in sorted(small) + [a + new for a in letters[:-1]]):
            s.run(out.append)
    return out


def lean_tables():
    """The tables that the words `seeds` in the Lean source force."""
    text = (Path(__file__).parents[2] / "Cleap/Bridge/REP74Find.lean").read_text()
    text = text[text.index("def seeds"):text.index("def table (")]
    text = text[text.index(":=") + 2:]
    text = text[:text.rindex("]") + 1]
    out = []
    for seeds in json.loads(text):
        s = Search(LETTERS[:6], words(LETTERS[:6]))
        known = [""] + ["".join(p) for p in combinations(LETTERS[:6], 2)] + ["".join(LETTERS[i] for i in w) for w in seeds]
        assert all(s.take(w) for w in known)
        while True:
            forced = [d for d, n in s.need.items() if n and len(s.live[d]) == 1]
            if not forced:
                break
            assert s.take(next(iter(s.live[forced[0]])))
        assert not any(s.need.values())
        out.append(frozenset(s.chosen))
    return out


def fits(tables, inside, turned):
    """All choices of a table without i, for each letter i of `inside`, that agree. `turned`: without the middle letter the
    other two run backwards."""
    def faces(i):
        rest = LETTERS.replace(i, "")
        if turned and i == inside[1]:
            assert inside[0] + inside[2] in rest
            rest = rest.replace(inside[0] + inside[2], inside[2] + inside[0])
        return [frozenset("".join(rest[ord(c) - 97] for c in w) for w in t) for t in tables]

    out = [{}]
    for i in inside:
        out = [{**f, i: g} for f in out for g in faces(i)
               if all({w for w in g if j not in w} == {w for w in f[j] if i not in w} for j in f)]
    return [frozenset().union(*f.values()) for f in out]


def attempt(job):
    fixed, w = job
    s = Search(LETTERS, [v for v in words(LETTERS) if set(w) <= set(v) or v in fixed], w)
    solutions = []
    nodes = s.run(solutions.append) if all(s.take(v) for v in sorted(fixed)) else 0
    return nodes, len(solutions)


def main():
    sizes = {}
    for n in (3, 4, 5, 6):
        tables = normal_tables(n)
        sizes[n] = len(tables)
        assert len(set(tables)) == len(tables)
    print("normal tight tables for 3 to 6 letters:", list(sizes.values()))
    assert list(sizes.values()) == [1, 3, 21, 6]
    assert set(lean_tables()) == set(tables), "the tables of the Lean source are others"
    print("the six tables of the Lean source are the same")

    counts, jobs = {}, []
    for k in (3, 4, 5, 6, 7):
        for inside in map("".join, combinations(LETTERS, k)):
            for turned in (False, True) if k == 3 and inside in LETTERS else (False,):
                found = fits(tables, inside, turned)
                counts[k, turned] = counts.get((k, turned), 0) + len(found)
                jobs += [(f, "".join(w)) for f in found for w in permutations(inside)]
    print("ways to fit, by letters of the absent word and turned:", counts)
    assert counts == {(3, False): 110, (3, True): 100, (4, False): 2, (5, False): 0, (6, False): 0, (7, False): 0}
    assert len(jobs) == 1308
    with Pool() as pool:
        results = pool.map(attempt, jobs, chunksize=4)
    nodes = sorted(n for n, _ in results)
    print(f"{len(jobs)} attempts, {sum(s for _, s in results)} tables, {sum(nodes)} nodes, at most {nodes[-1]}, "
          f"median {nodes[len(nodes) // 2]}")
    assert not any(s for _, s in results)

    small = {}
    for n in (3, 4):
        for k in range(1, n + 1):
            out = []
            s = Search(LETTERS[:n], words(LETTERS[:n]), LETTERS[:k])
            if s.take(""):
                s.run(out.append)
            small[n, k] = len(out)
            if n == 4 and k >= 3:
                print(f"one of them without {LETTERS[:k]}:", " ".join(sorted(min(out, key=sorted), key=lambda w: (len(w), w))))
    print("tables without the first k of n letters:", small)
    assert small == {(3, 1): 0, (3, 2): 0, (3, 3): 3, (4, 1): 0, (4, 2): 0, (4, 3): 18, (4, 4): 23}


if __name__ == "__main__":
    sys.exit(main())
