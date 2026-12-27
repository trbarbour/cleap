# Report: step M124 (a second search on the guards as they are)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M124 (PR 1017) · base: 6e7d9d4f, which has step M106 · Lean 4.36.0 · definitions and proofs: `Cleap/Bridge/M124Retry.lean` · tests: `M124Tests.lean` · measurement: `scripts/m124` · trace: `doc/trace/M124.md`

**A second search on the original guards brings the lost points back, and one budget for both searches is enough. With 1,000 divisors it recovers 23 of the 24 known lost points and all 23 that dividing loses on new requests. It displaces no answer, and that is proved. The price on the new requests is 14% more steps, 21% more divisors and 22% more time than dividing alone.**

- **Keep no part of the budget for the second search.** With 12 steps, keeping half displaces 527 answers and recovers 2 points.
- **A whole second budget isn't better.** It recovers every lost point, and still has fewer answers in total than one shared budget at 100 and 1,000 divisors.
- **With a short budget the second search hardly helps.** One shared budget then recovers 1 of 21 points (12 steps) or none of 7 (10 divisors).

No rule, command or default is changed.

## 1. The finder

Step M106 found that dividing each guard by its common divisor before the search gives more answers, and loses a few points. `retry` searches the divided guards first. After a stop it searches the guards as they are. The plans differ in who pays:

| Plan | First search | Second search | Proved |
| --- | --- | --- | --- |
| `shared` | the whole budget | what is left | loses no answer of `divided` (`shared_keeps`), stays within the budget (`spent_keeping`) |
| `quarter`, `half` (`reserved 4`, `reserved 2`) | the budget without that part | everything that is left | stays within the budget. It can lose answers of `divided` (`displaced`) |
| `extra` | the whole budget | the whole budget again | loses no answer of `divided` or of the original guards (`extra_keeps`, `extra_covers`), stays within twice the budget (`spent_extra`) |

The budget is the number of simplex steps and of divisors, and the divisions of the guards are paid from it. For every plan:

- **A request without a common divisor is searched once, with the whole budget** (`retry_primitive`). There is nothing to retry, so it has no extra steps and no extra divisors.
- **The evidence is about the original guards**, whichever search found it (`seek_excl`, `seek_result`).
- **"Nothing new follows" is said only if both searches say so** (`closed_both`). If one search ends that way and the other one at a limit, the limit is reported. If either search missed a divisor, the stop names it.

## 2. The smallest examples

| Request | What happens | Test |
| --- | --- | --- |
| `2a + 2b ≥ 9`, `b ≥ 3a` | dividing loses the point (0, 5). Each plan has it again: 2 steps and 3 divisors, then 6 steps and 3 divisors | `recovered` |
| the same, 3 divisors | `shared` stops and `extra` has the point. With 4 divisors `shared` has it too | `divisor_short` |
| the same, 7 steps | `shared` stops and `extra` has the point. With 8 steps `shared` has it too | `steps_short` |
| `2a ≤ 6b + 7`, `4a ≥ 4b + 3`, 2 divisors | `shared` and `extra` have (1, 0) after one search. **`half` displaces it**: each search has one divisor, and both stop | `displaced` |
| `a + b ≥ 5`, `b ≥ 3a` (primitive) | one search for each plan, with the whole budget | `primitive` |
| the first two as terms of the source language | a result exists, or the term is excluded | `request_result`, `request_excluded` |

## 3. The measurement

`scripts/m124/PROTOCOL.md` was fixed before the new requests were made. **Old** are the 19,000 requests of step M106, with its 24 lost points. **New** are 22,000 from another seed: 19,000 of the same five kinds, and 3,000 small ones where no guard has a common divisor. The complete output is in `recorded.txt`. A Python program worked out every derivation again from the original rows and put every point into them. All were right, and no two ways contradicted each other.

New requests, against `divided`. "Recovered" counts the answers that the original guards give and the divided ones don't. "Gained" includes others that only the two searches together have.

| Budget | Lost by dividing | Plan | Recovered | Gained | **Displaced** | Answers | Steps | Divisors |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 steps, 1,000 divisors | 23 | `divided` | | | | 20,043 | 77,735 | 1,301,322 |
| | | **`shared`** | 23 | 37 | **0** | **20,080** | 88,976 | 1,581,123 |
| | | `quarter` | 23 | 26 | 1 | 20,068 | 89,174 | 1,574,094 |
| | | `half` | 23 | 25 | 1 | 20,067 | 89,044 | 1,553,479 |
| | | `extra` | 23 | 23 | 0 | 20,066 | 88,923 | 1,796,137 |
| 1,000 steps, 100 divisors | 24 | `divided` | | | | 20,063 | 80,802 | 234,370 |
| | | **`shared`** | 15 | 28 | **0** | 20,091 | 90,945 | 269,963 |
| | | `quarter` | 17 | 31 | 1 | 20,093 | 92,071 | 264,763 |
| | | `half` | 17 | 47 | 1 | 20,109 | 91,541 | 258,163 |
| | | `extra` | 24 | 24 | 0 | 20,087 | 91,468 | 304,528 |
| 1,000 steps, 10 divisors | 7 | `divided` | | | | 19,924 | 79,688 | 89,530 |
| | | **`shared`** | 0 | 1 | **0** | 19,925 | 85,998 | 89,544 |
| | | `quarter` | 3 | 3 | **53** | 19,874 | 90,002 | 87,982 |
| | | `half` | 2 | 2 | **367** | 19,559 | 100,213 | 60,732 |
| | | `extra` | 7 | 7 | 0 | 19,931 | 90,065 | 98,036 |
| 12 steps, 1,000 divisors | 21 | `divided` | | | | 19,437 | 65,262 | 1,230,381 |
| | | **`shared`** | 1 | 1 | **0** | 19,438 | 67,046 | 1,327,633 |
| | | `quarter` | 1 | 1 | **188** | 19,250 | 67,339 | 1,294,331 |
| | | `half` | 2 | 2 | **527** | 18,912 | 68,748 | 1,505,760 |
| | | `extra` | 21 | 21 | 0 | 19,458 | 76,909 | 1,843,380 |

**The second search's own work** in `shared`, with 1,000 divisors: 774 second searches, 11,241 steps and 279,801 divisors, for 37 answers. So about one second search in 20 finds something. The old requests give the same picture: 806 second searches, 38 answers, none displaced.

**The 24 known lost points**, with 1,000 steps and divisors: `shared` recovers 23, the other plans all 24. In those 23 the divided search ended early, with nothing new to follow and at most 41 divisors used, so nearly the whole budget was left. In the last one (`old-mixed:1618`) the divided search had used all 1,000 divisors.

**Primitive requests:** 6,000 new ones, 3,000 with small and 3,000 with large coefficients. Answers, steps and divisors are the same as with one search, in every plan and budget.

**Time**, compiled, for all new requests with 1,000 steps and divisors, on an otherwise idle machine:

| | `scan` | `divided` | `shared` | `quarter` | `half` | `extra` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All, in seconds | 15.9 | 7.5 | 9.1 | 9.2 | 9.1 | 10.4 |
| 95% of the requests are below, in ms | 5.6 | 3.4 | 4.3 | 4.3 | 4.3 | 4.5 |
| Slowest, in ms | 12.8 | 10.7 | 12.7 | 12.6 | 14.3 | 17.6 |

The three plans with one budget can't be told apart by time. I read nothing into the medians (11 to 27 µs): on `plain`, where each way does the same work, the times differ by a third as well.

## 4. The rules that were fixed before

- **Better than `divided`:** `shared` is, at each budget, though by only one answer at 10 divisors and at 12 steps. `quarter` and `half` are with 100 and 1,000 divisors, and aren't with the two short budgets.
- **Recommended:** `shared`. It is the only plan with one budget that never displaces more than it gains.
- **`extra` is worth its second budget** with 100 and 1,000 divisors (20,087 against 20,065 answers, and 20,066 against 20,043). With 10 divisors or 12 steps it isn't: one search on the divided guards with twice the budget has 20,071 against 19,931, and 19,949 against 19,458.

**Against the scan that waits.** Step M106's `wait` leaves the guards alone, tries their common divisors first and defers the other divisors. On the same 19,000 old requests, with 1,000 divisors and against M46's order, `wait` gains 602 answers and loses 10 (step M106's report). `divided` gains 785 and loses 24. `shared` gains 800 and loses 1. So `wait` is the choice only where the guards may not be divided at all.

## 5. What I expected and what happened

- As expected, `quarter` and `half` displace far more than they recover with short budgets, and the plans differ by less than 0.3% otherwise.
- I expected `shared` to gain nothing with 10 divisors or 12 steps. It gains one answer in each case.
- **Fewer divisors can give more answers.** `half` has the most answers with 100 divisors, and `shared` beats `extra` although it may do less. With 1,000 divisors, eight exclusions and six points come only from both searches together. Step M106 saw this too: cuts fill the 60 facts that a search may keep. All eight exclusions are in the kind `mixed`, so I wouldn't build a rule on it.

## 6. Proposals

- **P1.** If the finder divides the guards (step M106's proposal), add the second search with one shared budget. The proofs say that it can't lose an answer that dividing gives.
- **P2.** Keep no part for the second search. If the budget is short, spend more on the divided guards first.
- **P3.** Report the work of both searches apart, as `Spent` does. The second search takes about a sixth of all divisors and rarely finds anything.

**Not met:** no plan with one budget recovers every point that dividing loses, and for `shared` that is what the budget costs: `divisor_short` and `steps_short` are the smallest cases. The requests are random ones. Only 10 of the 169 guarded queries in the repository had a guard with a common divisor (step M56), so for them the choice matters little. Nothing here was run in a command.

**Run again:** `lake build`, then `scripts/m124/run.sh DIR` (about ten minutes on four cores).
