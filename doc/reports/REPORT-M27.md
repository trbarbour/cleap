# Report: step M27 (choosing the next unknown, and looking for a sum before each step)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-526.md`, M27 (PR 554) · base: 3deb1612, which has PR 540 · code: `Cleap/Bridge/M27Both.lean` · tests: `M27Tests.lean` · measurement: `scripts/m27` · trace: `doc/trace/M27.md`

**The two improvements overlap a lot, and together they are better than either.** Step M22 removes next the unknown that leaves the fewest rows. Step M24 looks through the rows before each step and returns a sum of guards that it sees. On the 562 requests of set E that the command leaves open:

| | At 500: sum / none / stopped | At 200: sum / none / stopped |
| --- | --- | --- |
| Old order (M14) | 329 / 140 / 93 | 283 / 128 / 151 |
| Fewest rows (M22) | 392 / 155 / 15 | 381 / 152 / 29 |
| Old order, looking (M24) | 390 / 140 / 32 | 366 / 128 / 68 |
| **Fewest rows, looking** | **403 / 155 / 4** | **400 / 152 / 10** |

- **At 500 nothing is lost.** Every sum that any of the other three finds, the combination finds too. One certain end is lost, E:926, as in step M22.
- **At 200 one sum is lost**: E:1422, which the old order with scans finds.
- **There is little left to find.** Of the 562 requests, exactly 405 have a sum of guards that the check accepts, and 157 have none. The combination finds 403 of the 405.
- **For the same choice, looking loses nothing.** This is proved for all inputs. Between two choices it is false under a limit, and E:1422 is the counterexample.
- **New, and proved: an elimination that ends without a sum is right.** Then no multipliers at all pass the check. So a different order can lose a sum only by stopping.

I recommend the combination wherever step M14's elimination is adopted. Nothing in the command changes with this step.

## 1. What was built

`elimScan p t skip b` looks through the rows with M24's test `t`. Only if it sees nothing does it make the choice `p` and take one step, with M14's steps and limits. So a sum that is seen also saves the choice. `finder b` is the recommended form: `fewest`, no negative coefficient, and the first two scans left out.

## 2. What is proved

For every number of unknowns, every list of guards, every budget and every choice among the unknowns that are left:

| Statement | Theorem |
| --- | --- |
| On given guards, the run is M24's run in one fixed order, the one that the choice takes | `elimScan_eq`, `orderOf_order` |
| With the old order it is M24's elimination | `elimScan_given` |
| Looking gives the reply of the same choice without it, or a sum where that reply was a sum or a stop | `scan_reply` |
| Looking never uses more combinations, rows or size, so it stays within the budget | `scan_used`, `scan_within` |
| Every returned vector passes `refutesN` on the guards, and the pairs come first with their own certificate | `finder_spec` |
| The first two scans see nothing after the pairs | `skip_two` |
| **An end without a sum, in any order, with any limits: no vector passes the check** | `order_final`, `scan_final` |
| So if any vector passes, the elimination has one or says that it stopped | `lost_by_stop` |

**Why the refinement holds.** The brief asks for it or for the missing invariant. Nothing is missing: the choice depends only on the rows, and looking doesn't change them. So both runs make the same choices up to the point where the first one returns, and M24's theorems for a fixed order apply.

**Why an end is final.** If the elimination ends without a contradiction, it can be read backwards. Each step back gives the removed unknown its largest lower bound, and in the end all guards hold at one point, possibly with fractions (`point`). A sum that passes would exclude such a point. This answers a question that M22's and M24's reports left open, whether two orders that both end always agree. They do.

**What it doesn't say.** An end without a sum is no answer to the request: `2 · y = 1` has no sum, since 1/2 satisfies it, and yet no number does (`end_is_no_answer`).

## 3. Which systems change

The elimination is asked for the 4,890 of 10,000 systems where no pair passes. All four ways ran on the same systems, in the same process. `scripts/m27/outcomes.tsv` lists all 1,358 pairs of a system and a limit on which they differ, with the vectors. The runs of the old three agree with the records of M22 and M24 on every system that is listed there.

**Which ways find a sum.** The columns are the old order, fewest rows, the old order with scans, and both:

| Old | Fewest | Looking | Both | 500, open | 500, all | 200, open | 200, all |
| --- | --- | --- | --- | --- | --- | --- | --- |
| yes | yes | yes | yes | 329 | 570 | 283 | 508 |
| – | yes | yes | yes | 53 | 58 | 67 | 79 |
| – | yes | – | yes | 10 | 11 | 31 | 38 |
| – | – | yes | yes | 8 | 9 | 15 | 18 |
| – | – | – | yes | **3** | 6 | **4** | 8 |
| – | – | yes | – | 0 | 0 | **1** | 1 |

So at 500 the 63 new sums of M22 and the 61 of M24 share 53, and the combination adds three that neither has: E:3740, E:6789 and E:9137.

**From one way to the other, open requests at 500:**

| | From fewest rows | From the old order, looking |
| --- | --- | --- |
| New sums | 11: 611, 690, 1253, 3288, 3740, 6086, 6789, 8117, 8381, 9137, 9890 | 13: 196, 1226, 3740, 3886, 5101, 5405, 6306, 6789, 7435, 8309, 8656, 9137, 9836 |
| Stops that now end without a sum | 0 | 16 |
| Sums lost | 0 | 0 |
| Ends lost | 0 | 1: E:926 |

At 200 the same table has 19 new sums on the left, and 35 on the right with one sum lost, E:1422.

**The named systems at 500**, with the combinations:

| System | Old order | Fewest rows | Old order, looking | Both |
| --- | --- | --- | --- | --- |
| E:690 | stop, 242 | stop, 137 | `[0,1,2,0,0,2,0]`, 57 | `[0,3,4,0,4,6,0]`, 137 |
| E:926 | none, 180 | stop, 82 | none, 180 | stop, 82 |
| E:3288 | stop, 250 | stop, 87 | `[0,0,0,1,0,3,2]`, 42 | `[0,0,0,2,0,6,4]`, 87 |

At 200 their outcomes are the same.

## 4. What stays stopped

**The four open requests at 500:**

| System | Is there a sum? | Evidence |
| --- | --- | --- |
| E:926 | No | The old order ends (`none_926`) |
| E:1528 | No | The order 1, 4, 3, 2, 0 ends after 158 combinations (`none_1528`) |
| E:4048 | Yes, `[0,0,1,0,0,2,3]` | Another order finds it after 35 combinations (`missed`) |
| E:6841 | Yes, `[5,1,0,0,7,0,5]` | Another order finds it after 164 (`missed`) |

That gives 403 + 2 = 405 requests with a sum and 155 + 2 = 157 without. The 155 rest on the runs and on `scan_final`.

**All 13 at 500**, the nine others being requests that the table answers: 231, 463, 926, 1528, 1683, 3781, 4048, 4496, 6109, 6841, 6915, 7860, 8823. I tried every fixed order with scans on them, outside Lean. For two, E:1683 and E:4496, no order ends within 500 combinations.

**At 200, ten open requests stay stopped**: 869, 926, 1291, 1422, 1528, 3886, 4048, 6841, 8279, 9389. The sums of 869, 1422 and 3886 are found at 500.

**Every stop is by the number of combinations.** No run met the limit on rows or on size first.

## 5. Multipliers

**The choice changes most multipliers.** All of them pass the check on the original rows.

| At 500, systems where both have a sum: other multipliers | Open | All |
| --- | --- | --- |
| Both, against the old order | 244 of 329 | 392 of 570 |
| Both, against fewest rows | 179 of 392 | 262 of 639 |
| Both, against the old order looking | 262 of 390 | 409 of 637 |
| Fewest rows, against the old order | 208 of 329 | 344 of 570 |
| Old order looking, against the old order | 154 of 329 | 241 of 570 |

At 200 the first row is 202 of 283 and 336 of 508.

**They are the smallest on the whole**, though not for each system. Over the 570 systems where all four have a sum at 500, the largest multiplier is:

| | Median | 99% | Most |
| --- | --- | --- | --- |
| Old order | 8 | 1,920 | 156,672 |
| Fewest rows | 8 | 1,152 | 19,200 |
| Old order, looking | 5 | 150 | 2,304 |
| Both | 4 | 168 | 1,024 |

**If old multipliers must stay**, ask the old order first and the combination only where that stops, by M22's `orRetry`. That keeps all 329, by `orRetry_keep`, and also finds 403 sums, for nearly four times the combinations (218,437 against 58,556). The command has no elimination today, so there are none to keep.

## 6. Costs

**Combinations**, over all systems that the pairs leave:

| | 500: median / 99% / in all | 200: median / 99% / in all |
| --- | --- | --- |
| Old order | 16 / 380 / 205,972 | 16 / 178 / 149,623 |
| Fewest rows | 5 / 160 / 67,824 | 5 / 121 / 58,961 |
| Old order, looking | 16 / 355 / 183,718 | 16 / 170 / 139,094 |
| **Both** | **5 / 129 / 58,556** | **5 / 104 / 53,121** |

- **Against fewest rows it never needs more**, which is proved.
- **Against the old order looking it can.** Of the 4,751 systems that neither stops at 500, it needs fewer on 3,786, the same on 873 and more on 92. The worst is E:1422, with 485 instead of 44.

**Compiled time**, in µs, each the least of five runs, summed over all systems:

| | At 500 | At 200 |
| --- | --- | --- |
| Old order | 96,658 | 73,902 |
| Fewest rows | 59,721 | 56,486 |
| Old order, looking | 87,961 | 69,958 |
| **Both** | **55,754** | **53,800** |

Where the old order ends without a sum, looking adds about 2% to the choice's time at 500, as it did in step M24. No process used more than 94 MB.

**In the kernel**, in ms, one run each, at 500. The number beside a reply is its combinations, and the check is the check of the vector alone:

| System | Old | Fewest | Looking | Both | ms old | ms fewest | ms looking | ms both | ms check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| E:2562 | sum 48 | sum 16 | sum 47 | sum 16 | 127 | 71 | 110 | 73 | 3 |
| E:9498 | sum 241 | sum 122 | sum 42 | sum 121 | 746 | 403 | 118 | 347 | 3 |
| E:7020 | sum 488 | sum 25 | sum 487 | sum 16 | 1,787 | 132 | 1,706 | 108 | 3 |
| E:9333 | none 22 | none 14 | none 22 | none 14 | 70 | 81 | 77 | 88 | – |
| E:4746 | none 195 | none 6 | none 195 | none 6 | 632 | 63 | 691 | 61 | – |
| E:3273 | none 395 | none 75 | none 395 | none 75 | 1,561 | 313 | 1,643 | 300 | – |
| E:560 | stop 148 | sum 25 | sum 36 | sum 9 | 449 | 136 | 104 | 73 | 3 |
| E:9912 | stop 311 | sum 66 | sum 311 | sum 29 | 993 | 269 | 879 | 134 | 3 |
| E:2476 | stop 423 | sum 348 | sum 71 | sum 62 | 1,368 | 1,371 | 176 | 247 | 3 |
| E:905 | stop 115 | none 4 | stop 115 | none 4 | 338 | 70 | 367 | 69 | – |
| E:1291 | stop 351 | none 260 | stop 351 | none 260 | 1,185 | 1,063 | 1,223 | 1,104 | – |
| E:5084 | stop 430 | none 104 | stop 430 | none 104 | 1,455 | 381 | 1,544 | 462 | – |
| E:690 | stop 242 | stop 137 | sum 57 | sum 137 | 736 | 574 | 146 | 449 | 4 |
| E:926 | none 180 | stop 82 | none 180 | stop 82 | 587 | 315 | 613 | 344 | – |
| E:1422 | stop 344 | sum 486 | sum 44 | sum 485 | 1,150 | 1,964 | 127 | 1,654 | 4 |
| E:3288 | stop 250 | stop 87 | sum 42 | sum 87 | 802 | 404 | 120 | 316 | 3 |
| E:4048 | stop 200 | stop 136 | stop 200 | stop 136 | 625 | 615 | 642 | 566 | – |

These are single runs, so differences of some ten percent mean nothing. To check a found vector takes 3 to 4 ms, whatever the search took.

## 7. How the runs were checked

`summary.py` has an elimination of its own, with another representation of the rows. **All 39,120 runs are the same in both**: the ending, the limit that stopped it, the work and the vector. Those are four ways at two limits on 4,890 systems. Each vector is also checked against the guards as they were drawn.

It also asserts what section 2 proves: no system has a sum in one run and an end without one in another, and looking changes a reply only into a sum. It fails if a process failed, a system is missing, or a reply differs from `outcomes.tsv`.

## 8. Acceptance

| Brief | Evidence |
| --- | --- |
| Combine M22's pivoting with M24's scan | `elimScan`, `finder` |
| Fixed and dynamic orders, with and without scans, at 200 and 500, on identical keys | section 3; `scripts/m27` |
| Multipliers rechecked on the original rows | `finder_spec`; section 7 |
| Intersections, losses, changed vectors | sections 3 and 5; `outcomes.tsv` |
| Cost and stops | sections 4 and 6; `kernel.py` |
| E:926, E:690, E:3288 | section 3; `none_926`, `seen_both` |
| Early-return refinement for the same dynamic policy | `scan_reply`, `scan_used` |
| No assumption that a choice keeps successes under a cap | `choice_loses`, `choice_gains`; what does hold is `lost_by_stop` |

**Limits of the evidence:** the sets A to C were not run again, since M22 found no stop on them at 500. All counts are for generated systems, and nobody has yet shown that real queries look like them.

## 9. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Use `M27Both.finder` wherever step M14's `elimSharp` is adopted**, with the limits ⟨500, 500, 10^9⟩. This replaces P1 of REPORT-M22 and of REPORT-M24. Whether the command gets an elimination at all is still Tim's decision. |
| P2 | **Take 200 if the kernel keeps repeating the search.** It finds 400 of the 403 sums, and a run then costs under about a second. |
| P3 | **Stop improving the search for sums on this set.** At most two more of the 562 requests could gain one. The 157 without a sum need another kind of argument, such as rounding or a positive answer. |
| P4 | **Let a diagnosis say that an end without a sum is final**: "no sum of these guards refutes them", and never "there is a result". `scan_final` supports it. |

## 10. Checks and trusted inputs

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `scripts/m27/run.sh`, twice; `mypy --strict` on `summary.py`. **Left to CI:** the self-tests of the checks, the import job, and the self-tests and type check of the integration scripts, none of which this step touches.

**To repeat the measurement:** `lake build`, then `scripts/m27/run.sh DIR` with a new directory (under a minute), and `python3 scripts/m27/kernel.py DIR` (two minutes).

**Compiler settings.** Times and counts come from compiled code in the package `scripts/m27`, and from the kernel alone. The new definitions use no option of their own.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M27Tests`. No hole, choice or audit exception.

| Kind of claim | Rests on |
| --- | --- |
| The theorems of section 2, for all inputs | Lean's kernel |
| The tests, with the four systems of section 4 | Lean's kernel, on the systems written there |
| Counts, compiled times and memory | Lean's compiler, `scripts/m27` and the generator of `scripts/m14`; the counts also on the independent run |
| The fixed orders tried in section 4 | `summary.py` alone |

No result of an open pull request or of unreleased work was used.

**Open:** whether a choice that looks two steps ahead would reach E:4048 and E:6841, and how the finder does on real queries.
