# Seven fields after REP151B — a smaller six-field search

29 December 2026 · [Review](REVIEW-LEAN-AFTER-1379.md) · [Proof briefs](TASK-LEAN-AFTER-1379.md)

This calculation suggests that the two premises left by [REP151B](reports/REPORT-REP151B.md) can both be discharged using **restricted six-field faces**. It is independent computational evidence. The Lean lower bound remains 6,399. The claim needed is about seven fields only. There is no need to refute every six-field instance of [REP149](reports/REPORT-REP149.md).

## Common data

Write the three shared fields as 0,1,2. Remove the empty tail once. This subtracts its contribution at every deletion and cancels the empty surplus. The remaining table has no empty tail. It has no repeated tails, contains every singleton and has no pair. For any restriction to a set S keep only whole words on S. For deletion m in S, any word serving a demand over S minus m was already on S. Thus only surplus words wholly on S contribute. This is the same argument as REP84, with the empty baseline removed.

Omitting any one of 0,1,2 now gives a six-field table with bijective deletions and no empty tail. By [REP111](reports/REPORT-REP111.md), its triples have one of 90 arrangements. Each three-letter support carries a word and its reverse, identified by the middle letter. Intersections must agree. The [existing enumeration](../scripts/rep111/gluing.py) leaves twelve compatible triples of arrangements. Their union assigns a middle to every three-letter support except 012. These are necessary conditions only. There is no need to reconstruct any entire six-field table from its middles.

## Same three fields

Name the first absent word 012. On that support the counts of the two possible orders of each pair after deletion have to be 1 plus their multiplicity among the two deleted surplus words. At most three permutations give either pair order. If the two absent words agree on any pair, three occurrences are needed and at least one of the three possible servers is absent. Hence they reverse every pair. The other word is 210. The four remaining permutations are forced, since the two demands for any one deletion require four words in total.

Restrict to 012 and **any three** of 3456. Keep 012 in that order and rename the chosen three to 345 in any order. Each of the twelve arrangements yields the very same set of twelve signatures over those choices. In particular each admits `x3453453503453513524`, where x denotes those four forced words. It suffices to exclude that one six-field instance with both extras. The initial search took 149 recursive calls there.

## Five fields each

Rename the two supports to 01234 and 01256. Choose the first word p in any of 120 orders. There are three possible middles on 012. For either choice of r in 56, keep precisely 01234 plus r. This removes the second surplus word altogether. Name the fields in p order followed by r. The remaining absent word is 01234 in these coordinates. Reading all words backwards and reversing the first five names preserves the problem, so the reversed order of p followed by r gives a second valid encoding. The unknown order of the second surplus is immaterial.

For each of 12 × 3 × 120 inputs we therefore have up to four **necessary** projections. Excluding any one suffices. There are 360 distinct signatures across the projections. Grouping identical sets gives 32 pairs and 74 quadruples. I first searched all 360, then chose a low-cost representative of each set. The 106 representatives took 57,785 recursive calls in total in that first implementation, versus 1,344,682 for all 360. These are search counts, not estimates of Lean kernel time. The key saving over 1,070 general starts is using the other two common-field faces before projecting.

## Replay

The Python below regenerates the coverage sets and checks one selected projection from every set. A signature lists middle letters in lexicographic order of three-element supports on 012345. The initial arrangement is REP111's `bbaadefedabccdffedcf` in digits. For each demand, the residual number required is one plus its surplus multiplicity less the number of selected words already serving it. Force all or none of the remaining servers at either endpoint, reject an impossible count, and otherwise branch on a word being present or absent. The positive control is an ordinary six-field table with the real arrangement. The short and long cases have no completion in this search.

Run the block as a Python 3.9+ script **with assertions enabled**. The expected exclusion counts are 1 and 106. Use the representatives as hints only. A Lean checker must verify coverage and refutations independently, including demand upper bounds, and reject incorrect hints.

```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter

def words(s, k):
    return map("".join, permutations(s, k))

def triples(s):
    return map("".join, combinations(s, 3))

def key(s):
    return "".join(sorted(s))

def faces(m):
    seen = set()
    for p in words("0123456".replace(m, ""), 6):
        d = {key(p[int(x)] for x in t): p[int(v)]
             for t, v in zip(triples("012345"), "11003454301223554325")}
        sig = tuple(sorted(d.items()))
        if sig not in seen:
            seen.add(sig)
            yield d

def agree(a, b):
    return all(a.get(t, v) == v for t, v in b.items())

def encode(d, p):
    return "".join("x" if v == "x" else str(p.index(v))
                   for t in triples("012345")
                   for v in [d[key(p[int(i)] for i in t)]])

a, b, c = [list(faces(x)) for x in "012"]
joint = [u | v | w for u in a for v in b if agree(u, v)
         for w in c if agree(u | v, w)]
assert len(joint) == 12
short, long = set(), set()
for d in joint:
    short.add(frozenset(encode(d | {"012": "x"}, "012" + r)
                        for r in words("3456", 3)))
    for m, w in product("012", words("01234", 5)):
        long.add(frozenset(encode(d | {"012": m}, v + r)
                           for v in (w, w[::-1]) for r in "56"))
assert [len(short), len(long)] == [1, 106]
assert Counter(map(len, long)) == {2: 32, 4: 74}

def delete(w, m):
    return (m, w.replace(m, ""))

fields = "012345"
W = [w for k in range(1, 7) for w in words(fields, k)]
rows = defaultdict(list)
for i, w in enumerate(W):
    for m in fields:
        rows[delete(w, m)].append(i)
idx = {r: i for i, r in enumerate(rows)}
inc = [[idx[delete(w, m)] for m in fields] for w in W]
servers = list(rows.values())

def possible(code, extras):
    mid = dict(zip(triples(fields), code))
    state = [-1] * len(W)
    free = list(map(len, servers))
    need = [1] * len(rows)
    for w in extras:
        for m in fields:
            need[idx[delete(w, m)]] += 1
    trail = []
    def force(todo):
        while todo:
            i, b = todo.pop()
            if state[i] != -1:
                if state[i] != b:
                    return False
                continue
            state[i] = b
            trail.append(i)
            for j in inc[i]:
                free[j] -= 1
                need[j] -= b
            for j in inc[i]:
                if not 0 <= need[j] <= free[j]:
                    return False
                if free[j] and need[j] in (0, free[j]):
                    todo.extend((k, int(need[j] != 0))
                                for k in servers[j] if state[k] == -1)
        return True
    def solve():
        best, size = None, 100
        for j, n in enumerate(free):
            if 0 < n < size:
                best, size = j, n
                if n == 2:
                    break
        if best is None:
            return True
        i = next(k for k in servers[best] if state[k] == -1)
        mark = len(trail)
        for b in (1, 0):
            if force([(i, b)]) and solve():
                return True
            while len(trail) > mark:
                k = trail.pop()
                for j in inc[k]:
                    free[j] += 1
                    need[j] += state[k]
                state[k] = -1
        return False
    fixed = []
    for i, w in enumerate(W):
        if w in extras:
            fixed.append((i, 0))
        elif len(w) <= 2:
            fixed.append((i, int(len(w) == 1)))
        elif len(w) == 3:
            fixed.append((i, int(mid[key(w)] in ("x", w[1]))))
    return force(fixed) and solve()

assert possible("11003454301223554325", ())
for groups, chosen, extras in [(short, {"x3453453503453513524"}, ("012","210")),
                                 (long, set("""11150000001121343555
10113453552114313555
13113053053113513254
11010454551213144555
23452254502254512543
23452424502424514253
00050020552211552345
11150454501151544523
11153453051151353254
13113453053113513254
10113053552114313555
11100454541121354544
11100020341151552555
11050454541253514544
23452204542214542354
11150000001121344555
11100020341151553555
11102220551151342225
11413454501414154523
20002250002213552345
23450223551223554325
23452203352213352543
23450253351253354253
11152200551121552345
21112204552251112345
01002004303153553555
20012200342253552555
21452424502424514253
21102254552211342555
03453453503453513524
00100203042454554555
13103453553123143555
00050050353453153254
13103253553123143555
23053203553213553245
23050223551223554325
00050050353253153254
00010020543453353353
00100203041454554555
00010020543253353353
11150000001121342555
01002004303253553555
23452054542154543524
11013454551213144555
11403454551424314555
11012454551213144555
10003420002253552555
10113253552114313555
03003003503153153254
20452204542214542354
23050253351253354253
20012200342254552555
23452253052253152354
03013023043153553555
21452404552414554325
21112203552251112345
00010020352454544544
11102454541121354544
03013023043253553555
23452024552124553245
11103253351121543353
00150253501454544544
01112253553421112555
00010050551121343555
23453454303454314325
20452024552124553245
00010020353454544544
13453450543451542543
21102253552211342555
11010454541213154544
00050050542454514523
11102224551151342225
11152203551121552345
23150223551223554325
00050020552214552345
00400404053454514523
00010050551121344555
10003420002254552555
21452024552124553245
11102223551151342225
13453450353451352354
23453454053454154253
00050050541454514523
00050020341111114555
10113053352114513353
23453450543451542543
00100203052454544544
00010050342224552225
00050020341111113555
03453450543451542543
00410424301454554555
23453450353451352354
23400050551111114555
23450223351223354523
23050223351223354523
23452024542124543254
10003450002223552225
20452024542124543254
00100203051454544544
13453450343451342345
01002004503153353353
23150223351223354523
23450000001111112555
01002004503253353353
03453450343451342345
10113253352114513353""".split()), ("01234",))]:
    assert len(chosen) == len(groups)
    assert all(len(g & chosen) == 1 for g in groups)
    for code in sorted(chosen):
        assert not possible(code, extras), code
    print(len(chosen), "representatives excluded")
```
