# Seven shared fields and the deletion bound

[Review](REVIEW-LEAN-AFTER-811.md) · [Assignments](TASK-LEAN-AFTER-811.md) · [REP53](reports/REPORT-REP53.md)

**Finding for independent verification.** My finite enumeration rules out attaining the deletion bound with seven remaining fields. I get at least 1,958 tails at the empty prefix, hence at least 6,397 orders overall under REP46's criterion. This is a computational argument awaiting formal verification. It gives no matching upper bound. The application to deciding families uses the necessity direction of [REP54](https://github.com/trbarbour/cleap/pull/835), pending at the review cut.

## Why six-letter tables constrain seven

Fix the set of fields before the result. A tight table on k ≥ 2 remaining letters contains the empty word. Erasing any chosen letter gives **each** injective word on the other letters exactly once, by REP53. In particular a preimage of u is either u itself or an insertion of the erased letter into u. In the previous review I missed the first possibility in the abdec example. REP53 closes it by the collision with bdeca on erasing a.

Restrict a table to words **supported entirely inside** a subset of at least two letters. Each required preimage for a deletion inside that subset already lies inside it. Thus the restriction is tight. This operation discards entire words. Erasing the outside letters from every word would give a different object.

There are no one-letter words since they collide with the empty word. On each pair exactly one orientation occurs. On a triple the reverse of each chosen pair must appear as the deletion of the same three-letter word. Indeed, only a triple can supply a missing pair and each triple supplies one pair for each deletion. Hence the orientations have no directed triangle and define a total order. Relabel in that order. Every three-letter restriction is then the empty word, the three increasing pairs and the decreasing triple.

## Enumeration and obstruction

Choose a normalized table on each subset missing one letter and insist that their restrictions agree on intersections. Their union fixes every word of length less than k. A missing word of length k−1 now has to be supplied by exactly one full permutation. Each permutation covers its k distinct deletions. Reject those meeting an already covered word. Branch on an uncovered word with the fewest remaining choices, trying every choice. This covers all possibilities because the shorter requirements are already satisfied on proper subsets.

| Letters | Compatible choices of restrictions | Completed normalized tables |
| ---: | ---: | ---: |
| 4 | 1 | 3 |
| 5 | 243 | 21 |
| 6 | 148,485 | 6 |

For a normalized six-letter table, remove every word containing its i-th letter, renumber the remaining letters in order, and keep just the words of length five. Across the six tables, **the sets of possible results for i = 1 and i = 3 are disjoint**. Each has three possibilities.

Now take seven ordered letters a through g. The restriction omitting a would have to lose its third letter d to reach the common five. The restriction omitting d would have to lose its first letter a. Both must give the very same five-letter words on bcefg. The disjointness makes this impossible. The same restriction argument rules out tight tables for any larger alphabet.

For seven fields the old bound is `1957 + 7·326 + 21·65 + 35·16 + 35·5 + 21·2 + 7·2 + 1 = 6396`. At least the first summand increases. Independent choices for different prefixes remain possible.

## Reproduction

Run the following with Python 3.10 or later, assertions enabled. I also obtained the six-table count with a set-based exact-cover search. Both searches use the same mathematical reduction. The mask of a word of length n−1 lists its extensions to full permutations. Within a single facet the masks being summed are disjoint because the missing letter is fixed. The final checks independently recheck deletions of each returned table. They do not certify exhaustiveness.

```python
from itertools import permutations, combinations
from math import factorial

def embed(word, alphabet):
    return ''.join(alphabet[ord(c)-97] for c in word)

def extend(s, previous):
    # Choose one compatible table per facet. F contains only proper supports.
    n = len(s)
    facets = [''.join(t) for t in combinations(s, n-1)]
    permutations_n = [''.join(t) for t in permutations(s)]
    masks = {}
    for j, w in enumerate(permutations_n):
        for i in range(n):
            t = w[:i] + w[i+1:]
            masks[t] = masks.get(t, 0) | (1 << j)
    choices = []
    for a in facets:
        row = []
        for f in previous:
            g = frozenset(embed(w, a) for w in f)
            banned = sum(masks[w] for w in g if len(w) == n-1)
            row.append((g, banned))
        choices.append(row)
    compatible = {}
    for i in range(n):
        for j in range(i):
            left = s[n-1-j]
            right = s[n-1-i]
            for k, (g, _) in enumerate(choices[i]):
                for l, (h, _) in enumerate(choices[j]):
                    compatible[i,k,j,l] = ({w for w in g if left not in w}
                                            == {w for w in h if right not in w})
    owner = {t: facets.index(''.join(c for c in s if c in t)) for t in masks}
    def boundaries(indices, live):
        i = len(indices)
        if i == n:
            yield indices, live
            return
        for k, (_, banned) in enumerate(choices[i]):
            if all(compatible[i,k,j,l] for j,l in enumerate(indices)):
                yield from boundaries(indices+[k], live & ~banned)
    def cover(rem, live, selected):
        if not rem:
            yield selected
            return
        best = min((masks[t] & live for t in rem), key=int.bit_count)
        while best:
            bit = best & -best
            best -= bit
            w = permutations_n[bit.bit_length()-1]
            used = {w[:i]+w[i+1:] for i in range(n)}
            assert used <= rem
            nxt = live
            for t in used:
                nxt &= ~masks[t]
            yield from cover(rem-used, nxt, selected | {w})
    count = 0
    result = []
    for ids, live in boundaries([], (1 << factorial(n))-1):
        count += 1
        if any(not (m & live) and t not in choices[owner[t]][ids[owner[t]]][0] for t,m in masks.items()):
            continue
        F = frozenset().union(*(choices[i][k][0] for i,k in enumerate(ids)))
        for extra in cover(masks.keys()-F, live, set()):
            result.append(F | extra)
    print(n, count, len(result))
    return result

tables = [frozenset(['','ab','ac','bc','cba'])]
for n in range(4,7):
    s = 'abcdef'[:n]
    tables = extend(s, tables)
    for F in tables:
        for c in s:
            assert sorted(w.replace(c,'') for w in F) == sorted(
                ''.join(p) for i in range(n) for p in permutations(s.replace(c,''),i))
def signatures(i):
    a = s.replace(s[i], '')
    return {frozenset(''.join('abcde'[a.index(x)] for x in w)
                      for w in F if len(w)==5 and s[i] not in w) for F in tables}
print([len(signatures(i)) for i in range(6)])
assert len(tables)==6 and signatures(0).isdisjoint(signatures(2))
```


## A constructive upper bound

A separate greedy computation gives **2,422 tails**, hence **6,861 orders** using REP53 for all smaller alphabets. This part needs sufficiency only. For each letter c and word u omitting c, require one tail erasing to u. Keep the empty word. Take the first word of maximum uncovered score in lexicographic order, then reverse-delete redundant choices. The scores only decrease, so one scan per level suffices. The last assertions check the result independently of the selection rule.

```python
from itertools import permutations
s = 'abcdefg'
words = sorted(''.join(t) for n in range(8) for t in permutations(s,n))
rows = [[(c,w.replace(c,'')) for c in s] for w in words]
cols = {}
for i,row in enumerate(rows):
    for j in row:
        cols.setdefault(j,[]).append(i)
counts = dict.fromkeys(cols,0)
score = [7]*len(rows)
chosen = []
for level in range(7,0,-1):
    for i,row in enumerate(rows):
        if score[i] != level:
            continue
        chosen.append(i)
        for j in row:
            counts[j] += 1
            if counts[j] == 1:
                for k in cols[j]:
                    score[k] -= 1
keep = []
for i in reversed(chosen):
    if i and all(counts[j] > 1 for j in rows[i]):
        for j in rows[i]:
            counts[j] -= 1
    else:
        keep.append(words[i])
assert '' in keep and len(keep) == 2422
for c in s:
    assert any(c in w for w in keep)
    assert {w.replace(c,'') for w in keep} == {w for w in words if c not in w}
print(len(keep), len(keep)+4439)
```
