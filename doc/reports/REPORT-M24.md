# Report: step M24 (a sum of guards that is seen before the elimination ends)

24 December 2026 · brief: `doc/TASK-LEAN-PARALLEL-501.md`, M24 (PR 526) · base: fc304421 · code: `Cleap/Bridge/M24Early.lean` · tests: `M24Tests.lean` · measurement: `scripts/m24` · trace: `doc/trace/M24.md`

**Yes. Many valid multipliers are there before the step that stops the elimination.** The elimination of step M14 reads its result only when every unknown is gone. This step looks through the rows before each step, in M14's own order. On the 562 requests of set E that the command leaves open:

| | At 500: sum / none / stopped | At 200: sum / none / stopped |
| --- | --- | --- |
| M14's elimination | 329 / 140 / 93 | 283 / 128 / 151 |
| Looking for a row without unknowns | 339 / 140 / 83 | 295 / 128 / 139 |
| **Looking for a row without a negative coefficient** | **390 / 140 / 32** | **366 / 128 / 68** |

- **The second test does nearly all of it**, and it includes the first. It needs no new certificate: the rule `freeN` already accepts such a sum.
- **No success and no completed miss is lost.** This is proved for all inputs, for any order of the unknowns.
- **Returning at once is the better of the two ways.** It answers the same requests as remembering a candidate, never uses more combinations, and gives smaller multipliers. But it changes the multipliers of 154 of the 329 old successes. Remembering changes none.
- **The search costs little.** In compiled code it adds about 2% where there is no sum. In the kernel it is within the noise of single runs.

I recommend returning at once wherever M14's elimination is adopted, unless old multipliers must stay. Nothing in the command changes with this step.

## 1. What was built

A **candidate** is a row `Σ c · y + k ≤ 0` with `0 < k` whose multipliers the check `refutesN` accepts on the original guards. There are two tests on its coefficients:

- **`zeros`**: all are zero.
- **`nonneg`**: none is negative. As no unknown is negative, the row is impossible.

There are two ways to use a candidate:

- **`elimEarly`** returns the first one at once.
- **`elimHeld`** remembers the first one, goes on as before, and uses it only if a later step stops.

Both make M14's steps with M14's limits. The rows are looked through at the start and after each completed step, except the last, where M14 reads the result anyway. A step that passes a limit isn't completed, so its rows are never looked at. The order of the unknowns is a parameter. `finder` is the recommended form: M14's order, `nonneg`, return at once, and the first two scans left out.

## 2. What is proved

For every number of unknowns, every list of guards and every budget:

| Statement | Theorem |
| --- | --- |
| Every returned vector passes `refutesN`, in any order and with any test | `finder_spec`, by `M14Find.answer_ok` |
| The pairs come first, with the same certificate, and sums of two guards are always found | `finder_spec`, `finder_two` |
| Returning at once gives the old reply, or a sum where the old reply was a sum or a stop | `early_reply` |
| Returning at once never uses more combinations, rows or size | `early_used` |
| Remembering keeps every reply but the stops, multipliers included | `held_reply` |
| Remembering uses exactly what the old elimination uses | `held_used` |
| Both ways answer the same requests | `same_success` |
| `nonneg` answers whatever `zeros` answers, with no more work | `nonneg_first` |
| The check rejects no candidate that a test accepts | `backed_ok`, `scan_first` |
| Asking the check for every row would find nothing that `nonneg` misses | `backed_ok` |
| The first two scans see nothing after the pairs | `skip_two` |
| An elimination that ends without a sum has no vector at all | `done_ok` |

The theorems hold for any order that has each unknown once. `early_reply`, `same_success` and `backed_ok` use that order, and guards of the right width, which the guards of a program have.

**Why no success is lost:** a candidate stays until its next unknown goes, and there it is combined with the bound `0 ≤ y` (`stays`). So an elimination that ends always has a sum if it ever had a candidate.

**Bounds `0 ≤ y`.** They are rows of the elimination but not guards, so they have no multiplier. A row's coefficients can therefore be lower than those of the sum that its multipliers make. By `backed_ok` this never matters for the test: a bound lowers a coefficient only to zero, in the step that removes its unknown. The strict test has to wait for those steps, which is why it sees so little. `before_the_bound` is the smallest example.

**Equations.** An equation gives two rows with opposite signs, and both write into the same multiplier. That multiplier may be negative, and the check allows it only for an equation (`signed_equation`).

**The check inside the scan** is not needed for `nonneg`, by `backed_ok`. I kept it, because it makes soundness independent of these proofs. `unchecked_loses` shows what a wrong test would do without it: the finder would return a wrong candidate, refuse it, and lose the sum behind it.

## 3. The two systems of the review

The review's vectors pass, and so do their halves. In M14's order, at 500:

| System | M14 | `zeros` | `nonneg` |
| --- | --- | --- | --- |
| E:690 | stops after 242; the next step needs 7,322 | `[0,1,2,0,0,2,0]` after 242 | the same, after **57** |
| E:3288 | stops after 250; the next step needs 9,754 | stops as well | `[0,0,0,1,0,3,2]` after **42** |

So the old order finds half of each of the review's vectors. The review's own counts, 137 and 87, belong to another order of the unknowns.

**All 120 orders of the five unknowns**, each run at both limits. The number is how many orders find a sum:

| | E:690 at 200 | E:690 at 500 | E:3288 at 200 | E:3288 at 500 |
| --- | --- | --- | --- | --- |
| M14's steps | 0 | 0 | 0 | 11 |
| `zeros` | 8 | 18 | 14 | 25 |
| **`nonneg`** | **112** | **120** | **88** | **103** |

The scan helps by itself, and with it the order matters much less on these two.

## 4. Which replies change on E

The elimination is asked for the 4,890 of 10,000 systems where no pair passes. The table answers most of them already, and 562 stay open. `scripts/m24/outcomes.tsv` lists every reply that differs from M14's, by system and limit, with both vectors.

| With `nonneg` | At 200 | At 500 |
| --- | --- | --- |
| Old sums, all / open | 508 / 283 | 570 / 329 |
| New sums, all / open | 98 / 83 | 67 / 61 |
| Completed misses, all / open: unchanged | 4,000 / 128 | 4,115 / 140 |
| Still stopped, all / open | 284 / 68 | 138 / 32 |
| Old sums found with fewer combinations | 352 | 411 |
| Old sums with other multipliers, returning at once, all / open | 202 / 128 | 241 / 154 |
| Old sums with other multipliers, remembering | 0 | 0 |

**The 61 open systems with a new sum at 500:** 175, 234, 342, 560, 611, 690, 775, 822, 1253, 1422, 1447, 1559, 1824, 1834, 1952, 2272, 2381, 2474, 2476, 2752, 2849, 3009, 3046, 3288, 3323, 3697, 3835, 4171, 4521, 4707, 5200, 5277, 5463, 5504, 5544, 5918, 5927, 5981, 6083, 6086, 6195, 6372, 7196, 7332, 7848, 7918, 7939, 7948, 8001, 8117, 8381, 8532, 8655, 9153, 9359, 9382, 9746, 9774, 9890, 9912, 9976. The other six new sums are for systems that the table answers.

**At 200 the scan finds more than M14 finds at 500**, 366 against 329.

**With `zeros` no old multipliers change on E**, though 194 of the 570 old sums at 500 come a little earlier. I haven't proved that this always holds.

**The multipliers get smaller.** Over the 570 old sums at 500, the median of the largest multiplier falls from 8 to 5, and the very largest from 156,672 to 2,304. In 35 of the 570 it grows.

## 5. Costs

**Combinations at 500**, over all systems that the pairs leave:

| Old reply | Systems | M14, and remembering | At once, `zeros` | At once, `nonneg` |
| --- | --- | --- | --- | --- |
| Sum | 570 | 44,734 | 42,218 | **28,168** |
| None | 4,115 | 126,503 | 126,503 | 126,503 |
| Stopped | 205 | 34,735 | 34,504 | 29,047 |

**Compiled time**, in µs summed over the systems, each the least of five runs. "All scans" leaves none out:

| Old reply at 500 | M14 | `nonneg`, all scans | **`finder`** | Remembering |
| --- | --- | --- | --- | --- |
| Sum | 28,538 | 17,517 | **17,381** | 29,128 |
| None | 89,243 | 91,995 | **90,710** | 90,573 |
| Stopped | 20,532 | 17,530 | **17,468** | 20,700 |

- **The overhead on misses is about 2%**, or 3% with all scans. The scans read only rows with a positive constant.
- **The most memory a process used** was 105 MB.

**In the kernel**, in ms, one run each, at 500. The check is the check of the vector alone:

| System | Old reply | Combinations | Now | Combinations | ms M14 | ms all scans | ms `finder` | ms remembering | ms check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| E:2562 | sum | 48 | sum | 47 | 218 | 245 | 208 | 294 | 4 |
| E:9498 | sum | 241 | sum | 42 | 1,190 | 176 | 168 | 1,150 | 6 |
| E:7020 | sum | 488 | sum | 487 | 2,516 | 2,554 | 2,306 | 2,517 | 4 |
| E:9721 | none | 22 | none | 22 | 100 | 158 | 104 | 98 | – |
| E:4746 | none | 195 | none | 195 | 975 | 1,000 | 1,106 | 931 | – |
| E:3273 | none | 395 | none | 395 | 2,146 | 2,183 | 2,159 | 1,969 | – |
| E:560 | stop | 148 | sum | 36 | 938 | 157 | 147 | 762 | 7 |
| E:9912 | stop | 311 | sum | 311 | 1,486 | 1,244 | 1,265 | 1,564 | 6 |
| E:2476 | stop | 423 | sum | 71 | 2,242 | 470 | 316 | 2,080 | 7 |
| E:6841 | stop | 126 | stop | 126 | 563 | 606 | 618 | 577 | – |
| E:642 | stop | 287 | stop | 287 | 1,912 | 1,507 | 1,455 | 1,527 | – |
| E:5084 | stop | 430 | stop | 430 | 2,220 | 2,298 | 2,776 | 2,286 | – |
| E:690 | stop | 242 | sum | 57 | 1,467 | 236 | 240 | 1,611 | 7 |
| E:3288 | stop | 250 | sum | 42 | 1,174 | 196 | 218 | 1,331 | 7 |

Runs that do the same work differ by up to a quarter here, so the overhead can't be read from this table. The savings are far larger than that.

## 6. How the runs were checked

`summary.py` has an elimination of its own, with another representation of the rows. **All 61,560 runs are the same in both**: the ending, the limit that stopped it, the work and the vector. Those are six ways at two limits on 4,890 systems, and on two systems in 120 orders. Each vector is also checked against the guards as they were drawn. On every row with a positive constant it compares the test with that check, and they always agree, as `backed_ok` says.

It also fails if a process failed, a system is missing, or a reply differs from `outcomes.tsv`.

## 7. Acceptance

| Brief | Evidence |
| --- | --- |
| 1. A scan at the initial rows and after each step; zero coefficients, then nonnegative ones | `look`, `early`, `held`; `zeros`, `nonneg`; `seen_690`, `seen_3288` |
| 1. Every candidate checked on the original rows with `refutesN` | `scan`, `scan_ok`, `finder_spec` |
| 1. Implicit bounds and signed equality multipliers explained | section 2; `backed_ok`, `before_the_bound`, `signed_equation` |
| 2. Pair pass, first certificate, support two | `finder_spec`, `finder_two`, `pair_first` |
| 2. Sound whatever the order | `js` in every theorem; `reversed` |
| 2. At once against remembering: old successes and costs | `early_reply`, `held_reply`, `same_success`, `early_used`, `held_used`; sections 4 and 5 |
| 3. E:690 and E:3288 from the recipe, the review's vectors, the old order, 120 orders with limits | section 3; `review_vectors` |
| 3. A negative coefficient, a malformed multiplier, a vector exactly at the limit | `negative_coefficient`, `malformed`, `at_the_limit`, `other_limits` |
| 4. Saved work, overhead on misses, altered certificates by system, at 200 and 500 | sections 4 and 5; `outcomes.tsv` |
| 4. Stops, completed misses and successes apart; limits and table as they were | section 4; no library module in the diff |

**A note on the initial scan:** the brief asks for it, and `early` can do it. After the pairs it can't see anything, and neither can the scan after the first step, because such rows use at most two guards (`skip_two`). So `finder` leaves out both.

## 8. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Use `finder ⟨500, 500, 10^9⟩` wherever step M14's `elimSharp` is adopted.** Whether the command gets an elimination at all is still Tim's decision. |
| P2 | **Return at once rather than remember**, unless multipliers of an earlier elimination have been stored. The command has no elimination today, so there are none to keep. |
| P3 | **Consider the limit 200 if the kernel keeps repeating the search.** The scan still finds 366 of its 390 sums there. |
| P4 | **Try the scan together with another order of the unknowns.** The proofs already allow a fixed order. An order that is chosen on the way, as in step M22, needs a small extension. |

## 9. Checks and trusted inputs

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `scripts/m24/run.sh`. **Left to CI:** the self-tests of the checks, the import job, and the self-tests and type check of the integration scripts, none of which this step touches.

**To repeat the measurement:** `lake build`, then `scripts/m24/run.sh DIR` with a new directory (under a minute), and `python3 scripts/m24/kernel.py DIR` (3 minutes).

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M24Tests`. No hole, choice or audit exception.

| Kind of claim | Rests on |
| --- | --- |
| The theorems of section 2, for all inputs | Lean's kernel |
| The tests | Lean's kernel, on the systems written there |
| Counts, compiled times and memory | Lean's compiler, `scripts/m24` and the generator of `scripts/m14`; the counts also on the independent run |

No result of an open pull request was used, step M22's included.

**Open:** whether `zeros` always keeps the old multipliers; how the scan and the order of step M22 work together; and whether real queries look like the generated ones.
