# A smaller search for REP175A's broken case

[Review](REVIEW-LEAN-AFTER-1508.md) · [Proof assignments](TASK-LEAN-AFTER-1508.md#seven-fields)

This is my proposed reduction for seven fields. The counts below are independent finite checks of **necessary mask tests**. The implication from broken views to these tests needs Lean proofs. No bound changes.

## Label by presence before comparing order

Use the candidate of [REP171](reports/REPORT-REP171.md). Its two different presence questions make at least three occupied cells. When the double cell can be split by another presence, choose that presence first. Otherwise use a splitting comparison if one exists. With no split the repeated rows agree on everything.

On four candidate slots record the seven-bit masks of fields present. These masks, as a multiset, should project correctly on every deletion. Indeed, the anchors use at most four fields, so they can be seen together with any two presence bits. For triples use three presence anchors in the four-distinct case. In the double case the original two presences determine every presence bit, with no comparison needed. Compare visible triples and apply [REP170](reports/REPORT-REP170.md). Thus slot identities are disposable, including when two masks coincide after projection.

For a single further question Q, record its yes count **within each full mask**. It is visible with the separating presence columns (at most three) and is well defined by overlap. For three different masks the original two presence anchors, Q and any two further bits fit in six fields. In a deletion distinguish the projected masks with at most two surviving bits. Their joint counts with Q therefore agree with the candidate. Counts for coincident projections add. With four masks use the argument below instead.

## Four distinct masks

A **pair** of questions X,Y can witness a mismatch only if every deletion outside their support collapses two masks. For a direct proof, take such a deletion g. If it leaves all four masks distinct, at most one of the original presence anchors is missing. If the remaining two give three cells, a surviving bit splits the last pair. If they give fewer, choose a minimal original basis first. With a two-bit basis giving four cells, one surviving bit gives two pairs, and at most two additional bits split them. In either case the union of old and new bases has at most four bits. Together with X alone or Y alone that fits in six. So the individual answers on the four slots agree, forcing the joint count to agree too.

There are at least three fields outside X,Y. For each such g some two full masks differ exactly at g. Edges with different single-bit labels form a forest, since a cycle must flip every bit evenly. On four vertices there are at most three labels. Hence exactly three such fields, two disjoint comparisons, and a spanning tree. All other bits are constant along the tree. A globally absent bit would already glue by REP169. **The four comparison fields therefore give four tight faces.** Use REP94's two arrangements immediately. The example `five` has sizes 6667.

## Three distinct masks

Write D twice, with singleton masks S and T. Two presence anchors suffice, so all the degree-two moments with Q fit. For any two questions there are at least three outside fields. At most two field labels can collapse distinct masks on three vertices. Thus some deletion sees both questions with all three profiles distinct. This fixes the singleton contributions and the joint count on D by subtraction.

A failure for X,Y now requires both to split D. Otherwise their joint count is fixed by the individual D counts. With the chosen split C, the three relative flips on D must be inconsistent. Each of C,X,Y is a comparison of fields present in D. Every deletion outside their union must merge D with a singleton. If D stays separate, its two rows in that view realise all three pair counts. To transfer the D pair counts when S,T merge with each other, observe that they differ only at the deleted field g. A surviving bit separating D from both can replace the other original anchor while g separates S,T. Together these two bits and the two questions fit. The resulting individual counts are invariant by comparing the two bases with one question at a time. Thus this view also fixes D's joint counts.

If two different outside deletions each merge D with a singleton, all variation lies in those two bits, contrary to REP169. Hence C,X,Y use six fields in disjoint pairs. Call the last field g. **D and one singleton are the full mask and the mask missing only g, in either order.** The other singleton W lacks at least two of the six fields. Its ordered word can be recovered by comparing its singleton answers. For any of the six fields missing from W, the corresponding face has just W as surplus. Check empty W using REP111 (six such faces), an actual nonempty tail by irredundancy, and a short absent W by REP95. That should leave lengths four and five. The example `lone` has empty W.

## Enumeration to reproduce

With named fields and unordered masks I found 1,120 distinct quartets. Their sorted sizes and counts are 4555 (35), 4556 (210), 4566 (105), 4567 (210), 5566 (210), 5567 (105), 5667 (210), 6667 (35). For the double case I found 798 for each orientation, including 245 of length four and 105 of length five for W in each. These are filters, without order or table checks.

```python
from collections import Counter
from itertools import combinations
pc = int.bit_count
def unit(x):
    return x if pc(x) == 1 else 0

four = Counter()
for a,b,c,d in combinations(range(128),4):
    if a|b|c|d != 127:
        continue
    labels = unit(a^b)|unit(a^c)|unit(a^d)|unit(b^c)|unit(b^d)|unit(c^d)
    if pc(labels) >= 3:
        four[tuple(sorted(map(pc,(a,b,c,d))))] += 1
assert sum(four.values()) == 1120

three = Counter()
for d in range(128):
    for s,t in combinations(range(128),2):
        if d in (s,t) or d|s|t != 127 or pc(d&s&t)>4:
            continue
        outside = unit(d^s)|unit(d^t)
        if outside and d|outside == 127:
            w = t if unit(d^s) else s
            three[pc(d),pc(w)] += 1
assert all([three[k,i] for i in range(6)] == [7,49,147,245,245,105]
           for k in (6,7))
```

A surviving mask does not establish that any word order or table exists. Keep REP175A's other two cases independent.
