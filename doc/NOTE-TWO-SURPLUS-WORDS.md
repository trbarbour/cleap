# Reconstructing two surplus words

[Review](REVIEW-LEAN-AFTER-928.md) · [Assignments](TASK-LEAN-AFTER-928.md)

**Proposed lemma for checking.** On at least seven letters, a compatible family of unordered pairs of injective words on the one-letter deletions comes from a unique unordered pair of global words. Count multiplicity. Six letters do not suffice for this abstract lemma. This is a hand argument and a finite control, not a new minimum.

## How the question arises

Suppose 1,959 tails cover the demands on seven letters. Write Dᵢ for erasing i. In each Dᵢ image remove one copy of each of the 1,957 required words. The two remaining words form a multiset Pᵢ, possibly a doubleton of equal words. We have Dⱼ Pᵢ = Dᵢ Pⱼ for i distinct from j. Indeed the once-each part contributes exactly |v| + 2 copies of v after a further deletion (v itself and all insertions), independently of the order of the two deletions. Cancel those equal counts.

## Proof proposal

A feature of a word is either membership of a letter or the assertion that two named letters occur in a specified order. Each feature uses at most two letters. These features separate injective words. In any compatible family of **single** words on deletions indexed by a set J of at least four letters, reconstruct membership and order by using any deletion in J outside the letters in question. The overlap equation makes each read independent of the index. For transitivity choose an index outside the three letters. Sort the present letters by the resulting strict total order. Each supplied deletion agrees with the reconstructed word on every surviving feature. This also gives uniqueness. J need not be the whole alphabet.

If every Pᵢ has two equal entries, apply the single-word argument and double its answer. Otherwise choose a feature distinguishing the two entries of one Pᵢ. Let A be its support and J the indices outside A. For every index in J exactly one entry satisfies the feature, by projection to the overlap with i. Label the two entries by its truth value. Deleting two indices from J preserves the distinguishing feature, so the overlap equations now hold separately for each label. There are at least five such indices. Reconstruct global words p and q.

**The missing step is at the anchor letters.** Fix i in A. For each j in J, Dⱼ Dᵢ p occurs in Dⱼ Pᵢ. Suppose Dᵢ p differs from both entries of Pᵢ. For each entry take one separating feature. Together they use at most four letters. Choose j in J outside those four. Both differences survive deletion of j, a contradiction. Remove one matching occurrence of Dᵢ p from Pᵢ. By cancellation the remaining word agrees with Dᵢ q after every deletion in J, so it equals Dᵢ q. This handles equal projected entries as well. Uniqueness follows from the labels on J. A different distinguishing feature can only permute the two answers.

For a constructive implementation take the first distinguishing feature in an explicit enumeration, build both words and state uniqueness up to swapping. Sorting the interface's pair by an arbitrary external order would introduce another convention. Recovering p and q does not prove either is in the original table. If a reconstructed word occurs, removing that occurrence preserves deletion coverage. Check the empty-tail and field-membership requirements separately before invoking a smaller-cover theorem.

## A six-letter control

Keep three blocks ab, cd, ef in that order. In each deletion the damaged block is a singleton. Give the two intact blocks opposite orientations, both ways.

| Omitted | First | Second |
| --- | --- | --- |
| a | bcdfe | bdcef |
| b | acdfe | adcef |
| c | abdfe | badef |
| d | abcfe | bacef |
| e | abdcf | bacdf |
| f | abdce | bacde |

Deleting two letters in one block leaves the same pair of blocks with opposite orientations. Deleting across blocks leaves one intact block in both orientations. Hence all fifteen overlaps agree. A global word would make each pair of the three block orientations different, impossible with two orientations. I also checked all 1,957 injective words on these letters, including the empty word, and found no single candidate. This rules out gluing arbitrary compatible pairs at six. It does not say these particular pairs arise from a covering table.

```python
from itertools import combinations, permutations
s = 'abcdef'
P = dict(zip(s, [('bcdfe','bdcef'), ('acdfe','adcef'), ('abdfe','badef'),
                 ('abcfe','bacef'), ('abdcf','bacdf'), ('abdce','bacde')]))
def erase(i, j):
    return sorted(w.replace(j, '') for w in P[i])
assert all(erase(i,j) == erase(j,i) for i,j in combinations(s,2))
words = [''.join(t) for n in range(7) for t in permutations(s,n)]
assert len(words) == 1957
assert not any(all(w.replace(i,'') in P[i] for i in s) for w in words)
```
