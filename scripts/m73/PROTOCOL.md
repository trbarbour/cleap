# Step M73: what is compared

Written before the new requests were made or run.

**What was tried before.** The driver ran on step M61's 4,345 systems. There the finder gives up on 242, all advice finds a point for each of them, and the order of the remainders makes hardly
any difference. The advice `looked` was added after that look, so that the gain of `nearest` can be divided into the looks and the score. No advice was tuned.

- **New requests**, from seeds that no step has used:
  - `mixed`: 4,000 systems with two to four unknowns and three to six guards, coefficients from -3 to 3 and constants from -6 to 6 (step M36's shape), seeds 731 and 732.
  - `even`: 4,000 of the same shape, where the last unknown has the coefficients 0, 2 and -2, seeds 733 and 734.
  - `wide`: 900 systems with five to seven unknowns and five to ten guards, where the last unknown has the coefficients 0, d and -d with one d from 2 to 4 (step M45's shape), seed 735.
  - `missed`: `Q:734` of step M61, whose third column was missed there. It is reported alone.
- **Who is asked:** first step M30's finder on the original rows. The advice counts only where the finder gives up. Where it excludes, two pairs of advice are run for their trees.
- **Limit:** 256 classes for all hidden unknowns of a system together, and 20,000 steps of the finder. Every class counts that was looked at, also those that lead nowhere.
- **Hidden unknowns, one after another:** `written`; `smallest` magnitude first; `looked`, one look at each and then as written; `nearest`, one look at each and then by the point that failed.
- **Remainders:** `upwards` (step M61); `near`, the remainder of the failed point first; `moved`, the one first where the moved point fails the fewest needs.
- **Separately:** the unknowns are compared with the remainders `upwards`, and the remainders with the unknowns as `written`. The other pairs are run too.
- **The best column:** each hidden unknown alone with the whole limit. The fewest classes among those with an answer is a figure that no advice knows beforehand.
- **Measures:** systems with an answer; classes in all, median, 95% and most; steps of the finder; the systems with an answer within 1, 2, 4, 8 and 16 classes.
- **Checks in Python:** every point on the original guards; every hint, that it satisfies the rows and that no hidden number completes it; every derivation of every leaf; for products up to
  4,096 that each vector of remainders is in exactly one leaf. The classes of every pair of advice are computed again from the looks and the columns alone.

**Added after the run:** the line "taking turns", which the script computes from the columns that were measured. No program does this.
