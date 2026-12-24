# Report: step M22 (which unknown an elimination removes first)

24 December 2026 · brief: `doc/TASK-LEAN-PARALLEL-478.md`, M22 (PR 501) · base: b3d20536 · elimination: `Cleap/Bridge/M22Pivot.lean` · tests: `M22Tests.lean` · measurement: `scripts/m22` · trace: `doc/trace/M22.md`

**Yes, the order reduces the stops, and by a lot.** The new order removes, at each step, the unknown that leaves the fewest rows. With the limits of step M14 (500 rows, 500 combinations, numbers to 10^9), on the 562 requests of set E that the command leaves open:

| | Sum found | Ended without one | Stopped |
| --- | --- | --- | --- |
| Old order | 329 | 140 | 93 |
| **Fewest rows next** | **392** | 155 | **15** |

- **No sum is lost**, on any set. One system (E:926) that the old order ended on, without a sum, now stops.
- **It is cheaper.** Combinations fall to a third on E and on the requests of step M15, and to two fifths on A to C. That includes the systems where it does worse.
- **A smaller limit does more than the old one did**: at 200 the new order finds 381 sums, against 329 for the old order at 500.
- **Choosing costs about 30% of the new elimination's time.** On E the whole still takes less time than the old order, and on the small systems of A to C about the same.

I recommend the new order wherever step M14's elimination is adopted. Nothing in the command changes with this step.

## 1. What was built

`elimBy p` is step M14's `elimSharp` with a choice `p` before each step:

- **`fewest`** counts, for each unknown that is left, the rows after its step: those without the unknown, and one for each pair of a positive and a negative coefficient. The rows `0 ≤ y` count like the others. The least wins, and the first in the old order if there are several.
- **`given`** takes the unknowns in the old order.
- **The last unknown** is not a choice. Only there the sharpest bounds are taken, as in step M14.

`orRetry Q Q'` asks a second elimination only where the first one stops. `marks` lists the decisions of a run with their counts.

Both plug into step M14's finder, so the pairs still come first, and every vector passes the rule's check.

## 2. What is proved

For every number of unknowns, every list of guards and every budget:

| Statement | Theorem |
| --- | --- |
| The choice has the least count, and every unknown before it has a larger one | `fewest_spec` |
| A run is a run of M14's `steps` in some order of the same unknowns | `stepsBy_eq`, `orderBy_perm` |
| With the old order it is `elimSharp` | `elimBy_given` |
| What it uses is within the budget, whether it ends or stops | `elimBy_used` |
| Every row on the way is the sum of the guards that its multipliers say, in the guards' own order | `after_faithful` |
| Every proposed vector has one multiplier for each guard, and its constant is over zero | `elimBy_vectors` |
| Every returned vector passes `refutesN` | `M14Find.answer_ok`, for every fallback |
| A vector that pairs find is found, the same one | `M14Find.findRefutN_keep`, for every fallback |
| Every reply of the first attempt other than a stop is kept | `orRetry_keep` |
| Two attempts make at most the combinations of two budgets | `charged_le` |
| The row `0 ≤ y` stays until its unknown is removed, so an unknown always has a negative coefficient | `nonneg_stays` |

**Not proved:** that two orders which both end agree on whether there is a sum. They agree in every run here. An elimination that ends without a sum still claims nothing.

## 3. Which systems change

The sets are those of step M14: all of A, B and C (50,000 systems) and E (10,000). The control on A to C also has the 900 requests of step M15, whose rows include the equation of the requested value. The elimination is asked only where no pair passes.

**At 500:**

| Old order, then fewest | A to C, any | A to C, value | E, all | E, open |
| --- | --- | --- | --- | --- |
| Entered | 15,786 | 900 | 4,890 | 562 |
| sum, sum | 482 | 842 | 570 | 329 |
| none, none | 15,304 | 58 | 4,114 | 139 |
| **stop, sum** | 0 | 0 | 69 | **63** |
| **stop, none** | 0 | 0 | 109 | **16** |
| stop, stop | 0 | 0 | 27 | 14 |
| none, stop | 0 | 0 | 1 | 1 |
| sum, none or stop | 0 | 0 | 0 | 0 |

**At 200, the control:**

| Old order, then fewest | A to C, any | A to C, value | E, all | E, open |
| --- | --- | --- | --- | --- |
| sum, sum | 482 | 829 | 508 | 283 |
| none, none | 15,304 | 52 | 3,999 | 127 |
| stop, sum | 0 | 13 | 117 | 98 |
| stop, none | 0 | 6 | 204 | 25 |
| stop, stop | 0 | 0 | 61 | 28 |
| none, stop | 0 | 0 | 1 | 1 |

- **Every stop is by the number of combinations**, in both orders. No run met the limit on rows or on size first.
- **On the 900 requests the new order never needs more than 59 combinations.** The old one needs up to 450.

**The 63 open systems with a new sum at 500**, all of E: 175, 196, 234, 342, 560, 775, 822, 1226, 1422, 1447, 1559, 1824, 1834, 1952, 2272, 2381, 2474, 2476, 2752, 2849, 3009, 3046, 3323, 3697, 3835, 3886, 4171, 4521, 4707, 5101, 5200, 5277, 5405, 5463, 5504, 5544, 5918, 5927, 5981, 6083, 6195, 6306, 6372, 7196, 7332, 7435, 7848, 7918, 7939, 7948, 8001, 8309, 8532, 8655, 8656, 9153, 9359, 9382, 9746, 9774, 9836, 9912, 9976.

**The 16 that now end without a sum:** 590, 642, 860, 905, 1291, 1749, 2090, 4042, 5084, 6252, 6567, 6910, 7409, 8279, 9389, 9395.

**Lost:** E:926, which the old order ends on without a sum. `scripts/m22/changed.tsv` has every system whose ending depends on the order or the limit.

**The named systems.** The table answers E:197 and E:341 by a pair, and E:338 has a result. Run alone, at 500:

| System | Old order | Fewest | Fewest, up to 5,000 |
| --- | --- | --- | --- |
| E:197 | stops after 247; the next step needs 9,759 | stops after 79; needs 651 | a sum, 652 |
| E:338 | ends after 29, no sum | ends after 21, no sum | |
| E:341 | stops after 71; needs 736 | stops after 78; needs 562 | a sum, 563 |

## 4. Where it does worse

The choice looks one step ahead, so a cheap first step can lead to an expensive second one.

| | A to C, any | A to C, value | E |
| --- | --- | --- | --- |
| Both end at 500 | 15,786 | 900 | 4,684 |
| Fewer combinations with the new order | 9,137 | 667 | 3,780 |
| The same | 6,616 | 231 | 855 |
| More | 33 | 2 | 49 |
| The worst case | 23 to 41 (A:13973) | 18 to 19 | 233 to 430 (E:1592) |

- **The smallest kind of example** is A:19033 (`misled`). The unknown it takes first leaves 9 rows instead of 10, and in the end it needs 18 combinations instead of 8.
- **E:926** (`lost`): the old order ends after 180 combinations. The new one stops after 82, since its fourth step needs 612 more.

**What is still stopped.** Neither order ends on 27 systems of E, 14 of them open. I tried all orders of the five unknowns on them, outside Lean. For 18 some fixed order ends within 500 combinations, and for 9 none does. So better orders exist, but this choice doesn't see them, and trying all orders isn't affordable.

**Three systems need only a little more**: E:9137 needs 501 combinations, E:6086 520 and E:3781 554.

## 5. Costs

**Combinations at 500:**

| | A to C, any | A to C, value | E |
| --- | --- | --- | --- |
| Old order: median / 99% / most / all | 4 / 47 / 190 / 100,590 | 18 / 336 / 450 / 30,362 | 16 / 380 / 499 / 205,972 |
| Fewest: median / 99% / most / all | 0 / 17 / 120 / 41,428 | 9 / 33 / 59 / 9,298 | 5 / 160 / 500 / 67,824 |

**The choice** goes through the rows three times for each unknown that is left: for the zeros, the positive and the negative coefficients. That is not part of the budget, and it is bounded by the rows: at most 3 × `n` × 500 reads for a step.

| | A to C, any | A to C, value | E |
| --- | --- | --- | --- |
| Coefficients read for choices: median / most | 99 / 339 | 222 / 354 | 234 / 1,278 |

**Compiled time**, in µs, one thread. "Without choosing" is the same steps in an order fixed beforehand, so the difference is the cost of the choice:

| | A to C, any | A to C, value | E |
| --- | --- | --- | --- |
| Old order: median / 99% / all | 5 / 40 / 109,766 | 15 / 205 / 22,880 | 15 / 276 / 165,772 |
| Fewest: median / 99% / all | 6 / 31 / 116,293 | 14 / 45 / 14,321 | 14 / 148 / 103,306 |
| Fewest without choosing: all | 77,021 | 10,249 | 74,073 |

On the small systems of A to C the choice costs what it saves. On the others it pays.

**In the kernel**, in ms, one run each, at 500. The check is the check of the vector alone:

| System | Old order | Combinations | Fewest | Combinations | ms old | ms fewest | ms without choosing | ms check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| E:5673 | sum | 391 | sum | 19 | 1,892 | 155 | 103 | 5 |
| E:1169 | sum | 167 | sum | 78 | 795 | 444 | 393 | 4 |
| E:869 | sum | 411 | sum | 320 | 2,432 | 2,127 | 1,725 | 7 |
| E:2849 | stop | 133 | sum | 57 | 581 | 459 | 296 | 4 |
| E:4521 | stop | 138 | sum | 199 | 663 | 1,138 | 1,353 | 6 |
| E:1422 | stop | 344 | sum | 486 | 2,182 | 2,756 | 2,600 | 7 |
| E:3551 | none | 21 | none | 8 | 82 | 72 | 61 | – |
| E:6235 | none | 110 | none | 31 | 614 | 206 | 140 | – |
| E:8954 | none | 274 | none | 65 | 1,241 | 352 | 295 | – |
| E:1749 | stop | 64 | none | 40 | 241 | 238 | 189 | – |
| E:8279 | stop | 105 | none | 250 | 458 | 1,431 | 1,224 | – |
| E:1291 | stop | 351 | none | 260 | 1,827 | 1,366 | 1,325 | – |
| A:7622 | sum | 190 | sum | 41 | 819 | 201 | 169 | 4 |
| A:6559 at 0 | sum | 450 | sum | 17 | 2,142 | 190 | 93 | 10 |
| E:926 | none | 180 | stop | 82 | 1,283 | 505 | 366 | – |
| E:1592 | sum | 233 | sum | 430 | 1,150 | 2,447 | 2,875 | 4 |
| E:3740 | stop | 71 | stop | 86 | 333 | 538 | 395 | – |
| E:4048 | stop | 200 | stop | 136 | 944 | 916 | 762 | – |
| E:9137 | stop | 120 | stop | 500 | 625 | 2,824 | 2,578 | – |
| E:197 | stop | 247 | stop | 79 | 1,337 | 549 | 518 | – |
| E:341 | stop | 71 | stop | 78 | 305 | 592 | 370 | – |

- **A combination costs about 5 ms in either order**, as in step M14, so the worst case of one attempt stays at about 3 s.
- **The choices of a run cost up to about 0.4 s** in this sample.
- **E:1592 is the worst loss among systems that both orders end on**: 1.3 s more.
- **Single runs vary** by some hundred ms, which is why the steps without choosing are sometimes the slower ones.

**Memory.** Every process had an address space of 6 GB, of which Lean's runtime reserves about 3 without using them. The peak in use was 76 to 105 MB. The run without limits was not tried.

## 6. Certificates, and a second attempt

**The new order can find other multipliers.** Where both find a sum at 500, they differ on 153 of 482 systems of A to C, 265 of 842 requests, and 344 of 570 systems of E. All of them pass the check. `twoWays` is a small example, with `[8, 4, 12]` and `[4, 2, 6]`.

**This affects no certificate of today's command**, which has no elimination: the pairs come first and are unchanged. It would matter only if step M14's elimination were adopted first and its multipliers were then stored.

For that case `orRetry` asks the old order first and the new one only where it stops. On all systems of E that the pairs leave:

| At 500 | Combinations: median / 99% / most / all | Second attempts | Open: sums / stopped |
| --- | --- | --- | --- |
| Old order alone | 16 / 380 / 499 / 205,972 | – | 329 / 93 |
| **Fewest alone** | **5 / 160 / 500 / 67,824** | – | **392 / 15** |
| Old, then fewest | 16 / 420 / 830 / 223,218 | 205 | 392 / 14 |
| Fewest, then old | 5 / 228 / 620 / 72,877 | 28 | 392 / 14 |

Both attempts are charged here. The old order first keeps every one of its replies, by `orRetry_keep`, and costs three times as much. The other way round gains E:926 only, which has no sum. So one attempt with the new order is enough, unless old multipliers have to stay.

## 7. How the runs were checked

`summary.py` has an elimination of its own, with another representation of the rows. **All 86,374 runs, with 295,306 steps, are the same in both**: the order, the counts of every step, the work used, the limit that stopped it and the vector. Each vector is also checked against the guards as they were drawn. Section 2 proves the accounting for all inputs, and this check covers the compiled program.

## 8. Acceptance

| Brief | Evidence |
| --- | --- |
| 1. Smallest next row count, all rows counted, ties fixed | `nextRows`, `fewest_spec`; `tie`, `counts` |
| 1. Original row coordinates; sharpening only for the last unknown | `after_faithful`, `elimBy_vectors`; `lastCut` in `stepsBy` |
| 2. Every vector checked by the original predicate; pairs first | `M14Find.answer_ok`, `M14Find.findRefutN_keep`; `pair_first`, `query_none` |
| 2. Accounting proved, and checked trace by trace | `elimBy_used`, `charged_le`; section 7 |
| 2. 500 and 200; scoring apart | sections 3 and 5 |
| 3. E, the control on A to C, E:197, E:338 and E:341 within process limits | section 3; `scripts/m22/run.sh` |
| 3. New and lost systems, stops by reason, memory, time, replay | sections 3 and 5; `changed.tsv`, `kernel.py` |
| 3. A tie, an exact threshold, no positive or no negative rows, a misleading first choice | `tie`, `threshold`, `no_positive`, `no_negative`, `misled_costs`, `lost_and_kept` |
| 4. Worst cases beside totals | sections 4 and 5 |
| 4. How a retry keeps old certificates, both attempts charged | section 6; `orRetry_keep`, `lost_and_kept`, `solved` |
| 4. No claim from an elimination that ends without a sum | section 2 |

**Difference from the brief:** the control on A to C is the whole sets and not a sample, since that takes seconds. "No negative rows" can't happen for a system, by `nonneg_stays`, so that test gives the rows directly.

## 9. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Use `elimFewest ⟨500, 500, 10^9⟩` wherever step M14's `elimSharp` is adopted**, for sums of the guards and for sums with the requested value. Whether the command gets an elimination at all is still Tim's decision. |
| P2 | **Don't raise the limits.** With 500 combinations the new order finds 392 sums. In step M14 the old order found 382 with 5,000, and 402 with 60,000. |
| P3 | **If the kernel keeps repeating the search, consider 200.** The new order still finds 381 of the 392 sums there, for at most about 1.5 s an attempt. |

## 10. Checks and trusted inputs

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `scripts/m22/run.sh`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, the import job, and the self-tests and type check of the integration scripts, none of which this step touches.

**To repeat the measurement:** `lake build`, then `scripts/m22/run.sh DIR` (under a minute) and `python3 scripts/m22/kernel.py DIR` (3 minutes). `run.sh` fails if a run differs from the independent one or from `changed.tsv`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M22Tests`. No hole, choice or audit exception.

| Kind of claim | Rests on |
| --- | --- |
| The theorems of section 2, for all inputs | Lean's kernel |
| The tests | Lean's kernel, on the systems written there |
| Counts, compiled times and memory | Lean's compiler, `scripts/m22` and the generator of `scripts/m14`; the counts also on the independent run |
| The orders tried in section 4 | `summary.py` alone |

No result of an open pull request was used, step M17's included.

**Open:** whether two orders that end always agree; whether a cheap look two steps ahead would close the 18 systems that some order closes; and whether real queries look like the generated ones.
