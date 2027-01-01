# Report M203A: `#logic_neg_confirm` checks with functions written for the kernel

Base: main d9903a84. Tim decided this on 31 December 2026, on the result of [step M203](REPORT-M203.md). Theory: `Cleap/Bridge/M203Fast.lean`. Tests: `M203ATests.lean`, `M203Tests.lean`. Trace: `doc/trace/M203A.md`. Measurement and rules: `scripts/m203a`.

## 1. Result

**`#logic_neg_confirm` takes about a third of the time for long evidence**, with the same words, theorem and axioms in every request compared. Under Lean's ordinary limits:

| Evidence | Requests | Time, now to before | Control |
| --- | ---: | ---: | ---: |
| long | 13 | **0.331** | 1.011 |
| new in step M203 | 8 | 0.382 | 0.993 |
| dense | 62 | 0.477 | 1.013 |
| 1 to 15 lines | 623 | 0.731 | 1.000 |
| long and new, last line wrong | 21 | 0.711 | |
| long and new, first line wrong | 21 | 1.013 | |

- 13 exams take 5.0 s where they took 37.9 s.
- **With right evidence no request is over 100 ms slower** at the median.
- **A wrong first line is noticed later**, as Tim was told: by up to 0.39 s.
- **What was accepted still is.** A line that adds up more than about 1,000 rows is too deep for the new check, and there the check before decides.

The control is the command before, a second time in each round.

## 2. How

`M19Confirm.checked` asks the kernel for `confirmFastAny … = true` in place of `confirmRowsAny … = true`, or `confirmFast` for `confirmRows` where the request is about one value. Rows are kept in a balanced tree, and the functions are recursors that the kernel unfolds in one step. `confirmFast_eq` and `confirmFastAny_eq` prove for every request and all evidence that they are equal to `confirm` and `confirmAny`. So the theorem states what it stated.

**A second try.** Adding up a line recurses once for each row in it, about twice as deep as before. A line of 1,100 rows was accepted before, and the new check stops at Lean's recursion depth. So after such a stop the command asks the kernel whether a line adds up more than 500 rows (`longSum`), and if so the check before decides. Many lines alone are no problem: 1,200 short ones are accepted, and where each refers to the one before, the command before stopped at the heartbeat limit and the new one doesn't.

**A lower depth limit**, set by the user, can stop the new check at a shorter sum, or at evidence that needs a few levels more. So below Lean's ordinary limit of 512 the check before decides after every stop at the depth. The review of the pull request found this.

**Rows that the evidence doesn't use** hardly count for the depth: with 100, 1,000 and 3,000 unused guards the new check needs 5, 6 and 7 levels, and the check before 2. They do cost time, since the new check counts all rows first. That is also why a wrong first line is noticed later, and it is step M206's subject.

**The check before stays**, as `M19Confirm.rowsChecked` for that second try, and as the private command `#m203_before` for comparison.

**Other designs**

- *Lemmas about pieces.* They gave step M203 no further gain, and leave up to 46 constants. Their theorems are now in `M203Cuts`, which the command doesn't import.
- *A second try after every stop at the depth.* That was the first version. Where a large public number is the reason, both checks stop, and the answer took 0.5 to 1.3 s longer.
- *Adding up a line without the recursion.* It needs each partial sum worked out in full before the next row, for every line, to help evidence that no request here has. I didn't try it.

`M203Fast` is a file of 1.3 MB, where it had 12.6 MB in step M203. Two of its proofs go by constructors now, since `split` left equations of 4 MB.

## 3. What the command does and costs, before and after

`scripts/m203a/run.sh`, with the conditions fixed before in `PROTOCOL.md`. Times are from syntax to message.

**Long requests**, medians of four rounds in ms:

| Request | before | now | now to before |
| --- | ---: | ---: | ---: |
| exams-10 | 8,672 | 2,084 | 0.24 |
| exams-9 | 6,888 | 1,968 | 0.29 |
| dense-90-95 | 2,703 | 1,176 | 0.43 |
| bakery-100 | 2,311 | 794 | 0.34 |
| bakery-91 | 1,926 | 651 | 0.34 |
| dense-56-40 | 1,463 | 822 | 0.56 |
| exams-7 | 1,434 | 539 | 0.38 |
| bakery-70 | 1,129 | 431 | 0.38 |
| bakery-45 | 588 | 244 | 0.41 |
| exams-5 | 397 | 223 | 0.56 |
| dense-28-8 | 330 | 178 | 0.54 |
| fill-26-25 | 327 | 169 | 0.52 |
| bakery-28 | 280 | 136 | 0.49 |

**Dense requests**: from 0.38 to 0.81 of the time before. Each needs fewer heartbeats.

**Large requests**, one run each:

| Request | before, s | now, s |
| --- | ---: | ---: |
| bakery-160 | 6.0 | 2.0 |
| bakery-220 | 12.5 | 4.8 |
| bakery-300 | 19.0 | 5.2 |
| exams-11 | 15.1 | 2.6 |
| exams-12 | 27.7 | 3.8 |
| exams-13 | 37.9 | 5.0 |

**Wrong evidence.** Medians over 100 ms slower, all with the first line wrong, of two rounds:

| 10 exams | 9 exams | 7 exams | 100 days | 8 exams, new | 110 days, new | 82 days, new |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| +388 ms | +263 | +117 | +146 | +253 | +162 | +117 |

**Where checks stop**, step M139A's 37 requests, two commands in turns, six counted runs each. Every answer is the same: 4 accepted, 23 refused, 10 undecided.

The first counted run failed this part's condition: 23 requests took 0.5 to 1.3 s longer, all with the first version of the second try (section 2). The table is of the run after the correction. A chain is evidence whose lines refer to each other.

| Request, evidence right | before, ms | now, ms |
| --- | ---: | ---: |
| chain of 400 lines | 4,087 | 485 |
| chain of 100 lines | 303 | 108 |
| bounds of 1,000,000,001 | 597 | 517 |
| bounds of 5,001, a computed term | 576 | 690 |

The last is over the 100 ms limit, by 14 ms. Its two new runs differ by 0.3 s. Over twelve more runs of each command in turns, the medians are 556 ms now and 572 before (`answers-repeated.txt`), so I count it as scatter.

## 4. What a user can notice

- **One text differs.** If the evidence is behind an `opaque` constant, the command shows the kernel's own error, which quotes the check. It is called `M203Fast.confirmFastAny` now.
- The lemma behind the theorem says `confirmFastAny … = true`.
- Evidence can now be accepted that stopped at the heartbeat limit before.

## 5. Conditions

| | |
| --- | --- |
| 1. the same answers, and nothing that was accepted stops | held |
| 2. at most 0.45, 0.50, 0.65 and 0.85 of the time for long, new, dense and short | held |
| 3. no median over 100 ms slower with right evidence | held |
| 4. a wrong last line at most 0.85; a wrong first line at most 700 ms later | held; seven are over 100 ms |
| 5. no dense request needs more heartbeats | held |
| Part 1: no request that stops is 100 ms slower | **failed twice**: 23 requests in the first version, corrected; then one by 14 ms, not repeated in twelve more runs |

## 6. Tests

- `M203Tests` compares the command, the command before and step M203's three on every kind of evidence and refusal.
- `M203ATests`: which check accepted, a line of 1,300 rows with right and wrong evidence, one that is too deep for both, 100 and 300 rows with the depth limit 100, and the theorem.
- `M166ATests` and `M127Tests` name the new check. The tests of steps M19, M48, M98, M107A, M128A, M139A and M176A pass unchanged.

## Commands

```
lake build Cleap.Tests.M203ATests
LAKE_ARTIFACT_CACHE=false scripts/m203a/run.sh DIR    # about an hour, on a machine that does nothing else
python3 -B scripts/m203a/tables.py                    # the tables, from the recorded runs
```
