# Report: step M14 (elimination after the pair search, with a budget)

24 December 2026 · brief: `doc/TASK-LEAN-AFTER-451.md`, M14 (PR 452) · base: main e9da3fd · finder: `Cleap/Bridge/M14Find.lean` · client: `M14Client.lean` · tests: `M14Tests.lean` · measurement: `scripts/m14` · trace: `doc/trace/M14.md`

**Recommendation: ask an elimination with a small budget after the table, not inside the rule.** The variant is `afterTable (elimSharp ⟨500, 500, 10^9⟩)`.

- It keeps every old answer and its certificate. That is a theorem (`retry_check`, `retry_absent`).
- It finds all 194 sums that step M13 found beyond pairs on A, B and C, and none of them needs more than 200 combinations.
- It costs time only on a query that is unanswered today. In the kernel that is the search in pairs once more, 0.6 to 7.6 s in the sample of section 6, and usually up to 2.5 s for the elimination.

No rule, table or default is changed by this step. Switching the command's `freeN` or its checker is a decision for Tim (section 8).

**A correction to step M13.** `REPORT-M13` F2 said that system 338 of E made over ten million proposals and used up the memory. I had read a count of lines as a name. The ten million were made at E:197, which ended. E:338 has three unknowns and needs 77 combinations. The first system after E:197 that is too large is E:341. The brief repeats my error, so I tested E:338 and the systems that are really large (section 5).

## 1. What was built

`answer Q n rows` proposes the pairs and checks them. Only if none passes, and there are three guards or more, does it ask the fallback `Q`, and it checks what comes back. The reply says which of five things happened:

| Reply | Meaning |
| --- | --- |
| `pair` | a sum of two passed; the fallback was not asked |
| `sum` | a vector of the fallback passed |
| `twoRows` | at most two guards and no pair, so no sum exists; not asked |
| `noSum` | the fallback ended and none of its vectors passed |
| `stopped` | the fallback met a limit: which one, at which unknown, how much it needed, what it had used |

There are two fallbacks:

- **`elimWithin`** has the order and arithmetic of `fmProposer`.
- **`elimSharp`** differs at the last unknown. There every row bounds one number, so the sharpest upper and the sharpest lower bound decide, and one combination replaces all products. The last unknown is where most combinations are made.

There are two ways into a table: `inserted Q` puts the finder inside `freeN`, and `afterTable Q` asks it only where the command's checker gives no answer and doesn't know that there is none.

## 2. What is proved

All of it holds for every number of unknowns, every list of guards and every fallback, unless a line says otherwise.

| Statement | Theorem |
| --- | --- |
| A vector that pairs find is found, the same one | `findRefutN_keep`; in the rule, `findAtX_freeN_keep` |
| Every vector that is returned passes `refutesN` | `answer_ok` |
| Sums of at most two guards are always found | `thenSum_two` |
| `twoRows` is certain: no vector passes | `answer_twoRows` |
| The finder gives the vector of the two lists appended | `findRefutN_append` |
| Rows, combinations and largest number that are kept stay within the budget | `elim_used`; the counts are right by `startRows_length`, `fmStep_length` |
| An `elimWithin` that ends has exactly the vectors of `fmProposer`, and no list on its way was over the budget | `elimWithin_done`, `pairsThen_full` |
| An `elimSharp` that ends has some of `fmProposer`'s vectors, and at least one if there is any | `elimSharp_done` |
| After the table, every old answer and every old "no result" is kept with its certificate | `retry_check`, `retry_absent` |

**Not proved:** that an elimination finds a sum whenever one exists. An elimination that ends with no vector is reported as undecided.

## 3. The finder on the generated sets

The sets have the seeds of step M13 (A 7, B 11, C 13, E 17). On all 60,000 systems the finder gave the vector of the two lists appended.

| | A, B and C | E |
| --- | --- | --- |
| Systems | 50,000 | 10,000 |
| A pair passes | 17,563 | 5,110 |
| At most two guards, no sum | 16,651 | 0 |
| **Fallback entered** | **15,786** | **4,890** |
| – a sum, `elimWithin` / `elimSharp` | 482 / 482 | 598 / 653 |
| – ended without one | 15,304 / 15,304 | 4,191 / 4,230 |
| – stopped | 0 / 0 | 101 / 7 |

This is with an ample budget: 30,000 rows, 60,000 combinations, numbers to 10^18. Where `elimWithin` ended, both gave the same kind of reply.

**Times, compiled**, for one proposal, in µs:

| | Median | 99% | Most |
| --- | --- | --- | --- |
| Pairs, A to C | 17 to 18 | 126 to 133 | 1,423 |
| `elimWithin`, ample, A to C | 5 to 6 | 29 to 63 | 1,412 |
| `elimSharp`, ample, A to C | 4 | 22 to 35 | 693 |
| Pairs, E | 146 | 426 | 730 |
| `elimWithin`, ample, E | 26 | 7,891 | 24,694 |
| `elimSharp`, ample, E | 17 | 3,049 | 22,277 |

Checking the proposed pairs takes up to 2.2 ms more on E.

## 4. The tables

The table is `[guardAtom, letFree, guardsClash]` with `freeN` last or first, answered as the command answers. Here `elimWithin` has 5,000 rows and combinations, and `elimSharp` 500; both allow numbers to 10^9.

**New "no result" answers, `freeN` last:**

| | A | B | C | A to C | E |
| --- | --- | --- | --- | --- | --- |
| Open today | 161 | 52 | 98 | 311 | 562 |
| Closed by `elimWithin`, 5,000 | 87 | 41 | 66 | **194** | 313 |
| Closed by `elimSharp`, 500 | 87 | 41 | 66 | **194** | 329 |
| New answers for value 0 (`elimSharp`) | 35 | 22 | 26 | 83 | 213 |
| New answers for value 3 (`elimSharp`) | 20 | 14 | 26 | 60 | 165 |

- **There is no deviation from the 194 of step M13**, system by system.
- **On E, M13 had 315 and `elimWithin` has 313.** The two are E:6083 and E:9817. M13 allowed 5,000 combinations for each unknown, and this budget counts them over all unknowns: they need 10,165 and 5,095. `elimSharp` needs 5,174 and 221, so at 500 it has the second.
- **All 101 systems of E that M13 refuted by pairs and not by its limited elimination are kept**, with the same certificate. Pairs come first and have no limit.
- **What stays open on A to C** is 117 systems: 110 with no vector and 7 with two guards.

**Inside the rule or after the table.** Both answer the same requests, and no answer was lost either way. The difference is in the certificates of old answers:

| Old certificates replaced | A | B | C | E |
| --- | --- | --- | --- | --- |
| Inside, `freeN` last | 0 | 0 | 0 | 0 |
| Inside, `freeN` first: any result | 124 | 107 | 57 | 234 |
| Inside, `freeN` first: value 0 | 176 | 126 | 97 | 347 |
| Inside, `freeN` first: value 3 | 191 | 134 | 97 | 399 |
| **After the table, either order** | **0** | **0** | **0** | **0** |

The cause is simple: `freeN` now succeeds in its turn, and the later rule that used to answer is not reached. `M14Client.both` is the smallest example, and `M14Tests` `order` pins both certificates.

**Compiled time of a whole table**, for all systems of a set, `freeN` last, in ms:

| | A | B | C | E |
| --- | --- | --- | --- | --- |
| The command's checker | 6,007 | 2,704 | 8,352 | 28,493 |
| `elimWithin` inside | 4,811 | 1,732 | 6,006 | 21,428 |
| `elimWithin` after | 5,933 | 2,187 | 7,477 | 28,327 |
| `elimSharp` after | 5,916 | 2,181 | 7,384 | 27,667 |

The finder's own cost is too small to see here: the rows after the first do more work and took less time. The four were timed one after the other in this order, so don't read the differences as gains.

## 5. The limits

| What | How it is counted |
| --- | --- |
| Input rows | one for `≤`, two for an equation (one for each sign), none where an operand is unknown |
| Nonnegativity rows | one for each unknown, in the same count |
| Retained rows and products | the rows without the unknown plus all combinations of the step, compared with `rows` **before** the step |
| Combinations | over all steps together, compared with `combos` **before** the step |
| Growth | the largest coefficient, constant or multiplier, compared with `size` when the rows of a step are there |
| Pairs | no limit, as today |

- **A step that would be too large isn't started.** So a list never has more than `rows` rows, each of `n + m + 1` numbers for `n` unknowns and `m` guards.
- **The size is read after the step.** For one step a number can reach twice the square of the limit. The number of rows is already bounded there.
- **Nothing is cut.** A stopped elimination returns no vector at all.

**The tests the brief names** are in `M14Tests`: `zero_budget`; `thresholds` (with exactly what is used the sum is found, with one less of rows, combinations or size the reply names that limit and what was needed); `pair_first` (disabled fallback, zero budget, a fallback that proposes nonsense); `invalid` (wrong, negative, too short, too long).

**In a process with limited memory.** Each run has an address space of 6 GB at most, of which Lean's runtime reserves about 3 without using them. Peak memory in use, with the ample budget:

| Run | Reply of `elimWithin` | Peak |
| --- | --- | --- |
| Whole sets A, B, C and E, finder and tables | | 82 to 107 MB |
| E:338 | ends after 77 combinations, no sum | 82 MB |
| E:197 | a pair; asked alone, stops at the fifth unknown, which needs 10.8 million combinations | 82 MB |
| E:341 | a pair; asked alone, stops at the fourth unknown, which needs 38,814 rows | 82 MB |
| E:4958 | stops at the fifth unknown, which needs 186 million combinations; `elimSharp` finds the sum | 82 MB |

**The diagnosis has no place in a table's reply.** The reply says "unanswered" as before, and `diagnose` gives the reason beside it.

## 6. The budget

**Open systems closed, by the limit on combinations:**

| Limit | 50 | 100 | 200 | 500 | 1,000 | 5,000 | 60,000 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `elimWithin`, A to C (of 194) | 144 | 166 | 173 | 182 | 189 | 194 | 194 |
| `elimSharp`, A to C (of 194) | 176 | 188 | **194** | 194 | 194 | 194 | 194 |
| `elimWithin`, E | 118 | 156 | 202 | 236 | 270 | 313 | 356 |
| `elimSharp`, E | 169 | 233 | 283 | **329** | 353 | 382 | 402 |

**In the kernel**, in ms, for the finder on the guards. The command confirms a reply in the kernel and runs the search again there, so this is a cost to the user:

| System | Combinations, `elimWithin` / `elimSharp` | Pairs only | Then `elimWithin`, 5,000 | Then `elimSharp`, 500 | Check of the sum |
| --- | --- | --- | --- | --- | --- |
| A:1813 | 10 / 9 | 2,000 | 1,736 | 1,868 | 23 |
| A:64, no sum | 10 / 7 | 599 | 750 | 640 | – |
| E:7495 | 101 / 30 | 1,904 | 2,088 | 1,884 | 22 |
| E:3786, no sum | 100 / 100 | 6,769 | 6,495 | 6,343 | – |
| E:2268 | stopped after 491 / 492 | 5,155 | 7,299 | 6,779 | 40 |
| E:9774 | 989 / 588 | 6,664 | 10,810 | 7,077, stopped | 40 |
| E:1395, no sum | 962 / 528 | 4,671 | 9,864 | 4,397, stopped | – |
| E:1362 | 2,614 / 218 | 2,460 | 16,039 | 3,636 | 24 |
| E:6791, no sum | 2,494 / 2,494 | 4,095 | 18,047 | 5,388, stopped | – |
| E:5951 | 4,965 / 254 | 7,622 | over 30,000 | 8,055 | 30 |
| E:2950, no sum | 4,876 / 213 | 5,220 | over 30,000 | 7,228 | – |
| E:413, no sum | 16,780 / 484 | 2,594 | 5,893, stopped | 4,858 | – |
| E:2112, stopped | 445 / 445 | 7,037 | 12,948 | 11,955 | – |
| E:3740, stopped | 680 / 680 | 7,140 | 9,292 | 6,972 | – |

- **A combination costs about 5 ms**, so 500 of them cost about 2.5 s. One system, E:2112, took 4.9 s more: one run of each, and I didn't look into it.
- **After the table the pairs are searched a second time**, since `afterTable` asks the whole finder. The columns above show one search. A finder that skips the pairs there would need its own argument for sums of two.
- **Pairs without a hit cost more than that**, 0.6 to 7.6 s here, and are paid today.
- **A certificate is cheap to check**, 22 to 40 ms. A command that proves the certificate instead of repeating the search would save nearly all of the time in this table.
- Single runs vary by some hundred ms, which is why the longer search is sometimes the faster one.

**Budget: `⟨500, 500, 10^9⟩` with `elimSharp`.** A limit of 200 has every gain on A to C; 500 has 46 more on E. With 1,000 there are 24 more on E for up to 5 s.

**What the budget doesn't buy:** systems with many guards on five unknowns. Of the 402 that `elimSharp` can close on E with ample means, 73 stay open at 500.

## 7. Acceptance

| Brief | Evidence |
| --- | --- |
| Complete pair check first; elimination only on `none`; `refutesN` checks | `answer`, `answer_pair`, `answer_ok` |
| Old vector kept, new replies sound, support two for every number of unknowns | section 2 |
| Compared with append; entry measured | `findRefutN_append`; section 3 |
| Work bounded before allocation; each kind of row and growth specified | section 5; `elim_used`, `elimWithin_done` |
| Explicit diagnosis; no cut proof; pairs without a limit | `Elim.stopped`, `diagnose`, `M14Tests` `diagnoses` |
| Zero budget, thresholds, disabled fallback, invalid vector | `M14Tests`, named in section 5 |
| E:338 with limited memory | section 5, with the correction |
| A to C and E replayed; the 101; deviations from the 194 | section 4 |
| Exact replies and certificates; inside or after | section 4; `M14Tests` `order`, `answered`, `unanswered` |
| Peak memory, tail time, kernel cost, budget | sections 3, 5 and 6 |
| Shared files, defaults and CI unchanged | the diff has new modules, records and delivery files, and one corrected line in `REPORT-M13` |

## 8. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Give the command `afterTable (elimSharp ⟨500, 500, 10^9⟩)` for tables with `freeN`.** Every reply and certificate of today stays. It changes which queries are answered, so it needs Tim's decision. |
| P2 | **Let an unanswered reply carry the diagnosis**, so that a user learns "stopped, needs 28,662 combinations" from the command. It needs a field in the table's reply. |
| P3 | **Prove the certificate, not the search, in the command's kernel step.** It would turn seconds into tens of ms on the systems of section 6. It touches the generator. |

## 9. Checks, trusted inputs, and what is open

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, the import job, and the self-tests and type check of the integration scripts, none of which this step touches.

**To repeat the measurement:** `lake build`, then `scripts/m14/run.sh DIR` and `python3 scripts/m14/kernel.py DIR`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M14Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for the theorems and the tests. **Not proved, only measured:** every count and time. They come from compiled code and rest on Lean's compiler and on `scripts/m14`.

**Open:**

- Whether elimination is complete for sums. It is known for Fourier–Motzkin; no theorem here says it.
- Seven systems of E that neither elimination ends on within the ample budget.
- Whether real queries look like the generated ones. The budget is chosen on these sets.
