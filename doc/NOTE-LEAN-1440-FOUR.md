# Four surplus words on seven fields

[Review](REVIEW-LEAN-AFTER-1440.md) · [Assignments](TASK-LEAN-AFTER-1440.md#four-surplus-words)

This is a proof plan. The finite check below is independent of Lean. The proved lower bound stays at 6,400. The immediate goal is to localise a possible failure of gluing before trying to classify four global words.

## Data and observations

At 1,961 clean tails strip one required copy from each deletion demand. Expect four spare occurrences per deletion. Prove compatibility with multiplicity as in [REP140](reports/REPORT-REP140.md). A feature is presence of one field or strict precedence of two present fields. Each uses at most two fields. Any questions using at most six fields together have a joint histogram from a deletion, independent of which unused field was deleted, by overlap. Keep repeated words as separate occurrences.

If a field is always absent, take the four words at its deletion. Every other view agrees after erasing that field and already lacks it. Otherwise [REP139](reports/REPORT-REP139.md) and [REP94](reports/REPORT-REP94.md) should leave at least three variable presences for a real table. Every always-present field gives a tight face.

## Two different presence partitions

Choose two variable presences which are neither equal nor complementary on the four occurrences. Their joint table has three or four occupied cells. Thus there are at least two singletons and at most one doubleton. Any further feature has a known count in each cell. Any two further features can be read together with these anchors, using at most 1 + 1 + 2 + 2 fields.

The key is to align the doubleton **once**. If any feature separates it, fix that feature as the orientation. Its joint yes count with another feature inside the doubleton follows by subtracting the singleton contributions from their total joint yes count. This determines the two entries. When nothing separates the doubleton, copy its common answers twice. No ordering of the four occurrences is observable.

If a presence cuts out the doubleton by itself, three splitting features can always be compared inside it **provided** that presence can be included with them. This is automatic up to five fields. At six, the sole omitted field might be the needed anchor. Two singleton anchors also require care. Do not assume that a singleton with known pair margins can be subtracted from a triple histogram. The three rows 100, 010, 001 contain 00 on every pair, but no 000. Test for an inconsistent triangle of orientations and for a mismatch with a visible triple even when the orientations agree. Use the third variable presence and the implication from precedence to both presences to narrow the cases. A counterexample at the level of columns still has to survive the word laws and the cover equations.

## One presence partition

If all variable presences give the same unordered split, fix a side by a reference presence. Any one of at least three variable fields can label it, reversing the bit when required. For any three features pick a labelling field which still leaves some field unused. If the union has size six, choose one inside it. For smaller unions any will do. Compare two choices first for single features and pairs. For triples of six-field support, both admissible labels are inside the union.

* **2 + 2.** Within each side the conditional triple histograms give transitivity of relative flips. Orient each side separately.
* **1 + 3.** Remove the identified singleton on every view. If a field is absent throughout the three, use its deletion to glue them. Otherwise every field is present throughout the three wherever visible. The residual triples are permutations. Keep this case separate. Appending an empty word to [REP136](reports/REPORT-REP136.md) gives compatible quartets with this presence pattern. A global solution would have one empty word and three full words by pairwise presence counts, contradicting REP136. Only a property of actual covers can rule this out.

## What a join must prove

Agreement of pair counts alone does not identify a multiset of four rows. For each deletion show that its own four occurrences can be permuted to the constructed rows on **all** surviving features. For missing anchors there is a small uniqueness argument. Two multisets of four binary rows with the same triple and lower marginals coincide. Split on a varying column. The conditional marginals through pairs are known on each side of size at most three. A varying column on three rows splits them into groups of size at most two, where single marginals alone might not suffice. Instead orient every nonconstant column on three rows by its unique minority slot. Pair counts tell exactly which minority slots coincide, hence determine the rows up to permutation. Two rows use relative flips. This proves uniqueness given existence. Compare **every** visible triple with the candidate before applying it. Only then extract words, checking presence, totality and transitivity on each triple of fields. Verify deletion equality as multisets. A conditional lemma with an explicit obstruction is preferable to an unjustified join.

## Independent finite check

I enumerated ordered four-bit masks A, B, X, Y, including constant X and Y. There were 36,864 assignments with three occupied anchor cells and 6,144 with four. Within each fixed A,B, the key below never gave two answers. This checks the subtraction step only. It does not check simultaneous alignment, existence or the table premises.

```python
from itertools import product
counts = {3: 0, 4: 0}
for a, b in product(range(16), repeat=2):
    cells = [2*((a >> i)&1) + ((b >> i)&1) for i in range(4)]
    if len(set(cells)) < 3:
        continue
    def hist(x):
        return tuple(sum((x >> i)&1 for i in range(4) if cells[i] == j)
                     for j in range(4))
    seen = {}
    for x, y in product(range(16), repeat=2):
        key = hist(x), hist(y), (x & y).bit_count()
        assert seen.setdefault(key, hist(x & y)) == hist(x & y)
        counts[len(set(cells))] += 1
assert counts == {3: 36864, 4: 6144}
```
