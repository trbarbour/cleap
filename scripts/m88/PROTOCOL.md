# Step M88: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-811.md`, M88. Tree: 01be3ec8 with `Cleap/Bridge/M88Plan.lean` and `M88Size.lean`. When this was written `translate` had run on no request.

**The questions:** how much longer does a derivation get when it is carried back to the original rows, with a copy for each use and with shared rows? What does it cost, next to the
search that found it? Is it longer than what the finder gives when it is asked about the original rows directly?

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `known`, `fresh`, `wide`, `m45`, `thousands` | step M70's five sets, unchanged. None was made for this step | 58, 2,000, 2,000, 4,345, 1,000 |
| `doubled` | `s_0 >= 1`, `p_k >= s_(k-1)`, `q_k >= s_(k-1)`, `s_k >= p_k + q_k`, `s_K <= 2^K - 1`, for K from 1 to 10. Made to be bad for copies | 10 |

As in step M70: step M53's chain takes out all unknowns but the first in the written order, with at most 100 rows. Then step M46's finder gets the last rows, with 1,000 simplex steps.
**A case** is a request that is excluded there, with at least one link. All others are counted, by reason, and not translated.

## The measures

1. For each case both translations pass `check` on the original rows, and `scripts/m26/join.py` works them out again without Lean. Any failure ends the run.
2. Lines: of the last derivation, with copies, with shared rows, and the finder's on the original rows where it excludes. For each case the counts must be within `by_depth` and
   `by_rows`.
3. The largest number, in binary digits: in the original rows, in all rows of the chain, in the last derivation, in the translated one. The last must not be above the two before it
   (`translate_numbers`).
4. Time of the compiled code: chain and finder together, translation, and check of the translation, each way. Median of three runs, the second with the two ways exchanged. Losses are
   counted per case as well as the sums.

**The rule:** sharing is recommended if no case has more lines with it, and if translation and check together take less time in all sets, or the same within 5%. If copies are quicker in
the ordinary sets, the report says so and gives the case for a bound instead.

## Added after the first run

With at most 100 rows the chain stops in the family `doubled` after 5 links, for every K from 2 on: the rows multiply faster than the copies. So the family runs a second time with at most
1,000 rows (`doubled1000`). Nothing else was changed, and the rule above doesn't use this set.

The table above gives step M70's upper limit for `known`. The set has 45 requests.
