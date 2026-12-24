# Report: step M17 (the table, then sums of the guards, then sums with the requested value)

24 December 2026 · brief: `doc/TASK-LEAN-AFTER-476.md`, M17 (PR 476) · base: main c524fd6 · path: `Cleap/Bridge/M17Both.lean` · tests: `M17Tests.lean` · measurement: `scripts/m17` · trace: `doc/trace/M17.md`

**The two searches compose at the proposed budget.** With 500 rows, 500 combinations and numbers to 10^9 for each search:

- **All predictions of the brief hold exactly**: 829 / 52 / 19 at 200, 842 / 58 / 0 at 500, and 194 and 329 more "no result" answers.
- **No old answer or certificate changes.** That is a theorem, and the 100,000 requests agree with it.
- **Of the 1,043 requests for a value that the table leaves open on A, B and C, 985 are closed**: 143 by a sum of the guards, 842 by a sum with the equation. The other 58 have no such sum at all.
- **Lean's kernel accepts all 1,508 new answers**, each in 60 ms or less, from its multipliers alone.
- **The added time is under 1% of the table's** in compiled code. The way step M14 proposed for the first of the two searches repeats most of the table's work and adds about 60%.

I found no reason to abandon these limits on these sets. Nothing in the command changes with this step. Adopting the path is Tim's decision, and what its reply may then claim is the subject of M18.

## 1. What was built

`both L tbl ρ e v` answers a request for the value `v` in three stages:

| Stage | Asked | Does |
| --- | --- | --- |
| 1. The table | always | the reply of the command's checker, kept as `old` |
| 2. A sum of the guards | the table has no answer and has `freeN` | an elimination on the guards; a sum excludes every value |
| 3. A sum with the equation | still open, the table has `valueClash`, and the result is read as an equation | an elimination on the guards and the two rows of "result = v"; a sum excludes `v` alone |

The outcome is the old reply, a verdict beside it (`kept`, `noResult` or `excluded`), and for each stage either its reply or why it wasn't asked. "No answer" includes the old exact miss ("no rule applies"): that is exact for the old rules only.

`bothAny` is the path for any result. It has stages 1 and 2 only, and its type has no place for the exclusion of one value.

**Stage 2 doesn't search the pairs again.** `freeN` searched them in stage 1 for the same guards, and that they failed follows from the open reply (`pairs_failed`). So the elimination alone gives the reply of the whole finder of step M14 (`guards_answer`).

## 2. What is proved

For every program, input, value, table and pair of eliminations, whatever they propose:

| Statement | Theorem |
| --- | --- |
| The old reply is the reply of the command's checker, with its certificate and its listing | `both_status`, `bothAny_status` |
| Where the table has an answer, the verdict is `kept` and no stage is asked | `both_old`, `bothAny_old` |
| A verdict on a value means that the value isn't derived. The premise is `Total v` | `Verdict.excl` |
| A total value that is derived is never excluded | `both_of_derives` |
| A verdict on any result excludes every total value | `AnyVerdict.excl` |
| Every sum that comes back passes the check of its rule | `guardReply_ok`, `valueReply_ok` |
| With `freeN` in the table, stage 2 gives the reply of step M14's finder | `guards_answer` |
| Without `freeN` there is no verdict from the guards, without `valueClash` none from the equation | `both_noFree`, `both_noValue` |

**Not proved:** that a sum is found whenever there is one. A search that ends with nothing leaves the request open, with no claim.

## 3. The 900 requests of step M15, without the table

The key is the set, the index and the value. The elimination runs alone on rows that Lean builds again from the generated system; they equal the rows recorded in step M15.

| Limit on rows and combinations | Sum | Ended without one | Stopped |
| --- | --- | --- | --- |
| 200, predicted | 829 | 52 | 19 |
| 200, found | **829** | **52** | **19** |
| 500, predicted | 842 | 58 | 0 |
| 500, found | **842** | **58** | **0** |

- **Every multiplier vector passes `valueSumOk`**, and an exact check in Python. All vectors at 200 are the same at 500.
- **The 13 gained from 200 to 500** are A:1161 at 0, A:6553 at 0 and 3, A:6559 at 0, A:10811 at 3, A:11022 at 0 and 3, A:12374 at 0, A:12479 at 3, A:17688 at 0 and 3, and A:18771 at 0 and 3.
- **The three that step M15 closed with supplied vectors** (A:12374 at 0, A:18771 at 0 and 3) are found with none supplied. `M17Tests` repeats them in the kernel.
- **Pairs with the equation add nothing**: no request falls to a pair where the elimination has no sum. So stage 3 doesn't search pairs, which would cost a median of 3,230 µs against 21.

Against the outcomes that step M15 recorded:

| Recorded outcome | Requests | Sum at 500 | None at 500 |
| --- | --- | --- | --- |
| A sum, with the one that M15 also proved by a cycle | 839 | 839 | 0 |
| Closed by a supplied vector | 3 | 3 | 0 |
| A witness: the value is a result | 11 | 0 | 11 |
| A proof by two cases | 2 | 0 | 2 |
| Open | 45 | 0 | 45 |

## 4. The whole path

The table is `[guardAtom, letFree, guardsClash, valueClash]` with `freeN` last or first. The requests are the values 0 and 3 for all 50,000 systems of A, B and C, and "any result" for A, B, C and E.

**With both rules in the table.** The two orders give the same open requests and the same verdicts.

| Requests | In all | Open after the table | Closed in stage 2 | Closed in stage 3 | Left | of these stopped |
| --- | --- | --- | --- | --- | --- | --- |
| Values 0 and 3, A to C | 100,000 | 1,043 | 143 | 842 | 58 | 0 |
| Any result, A to C | 50,000 | 311 | **194** | – | 117 | 0 |
| Any result, E | 10,000 | 562 | **329** | – | 233 | 93 |

- **There is no deviation from the 194 and the 329**, system by system.
- **Stage 3 is asked for exactly the 900 requests of section 3**, and its replies are the same ones.
- **Changed old replies or certificates: 0.** The summary compares each one.

**By the kind of old reply**, values on A to C:

| Old reply | Guards | With the equation | Requests | Verdict |
| --- | --- | --- | --- | --- |
| Not exact | sum | not asked | 143 | no result |
| Not exact | no sum | sum | 741 | value excluded |
| Not exact | at most two rows | sum | 79 | value excluded |
| Not exact | no sum, or at most two rows | no sum | 57 | open |
| **Exact miss** | at most two rows | sum | **22** | value excluded |
| **Exact miss** | at most two rows | no sum | **1** | open |

So 22 of the 23 old exact misses are wrong as statements about the new path. A path that stopped at an exact reply would lose them, and one that kept the word "exact" would say something false. This is the case for M18.

**With a rule off**, values on A to C:

| Table | Open | of these exact | Closed in stage 2 | Closed in stage 3 | No sum | Stopped |
| --- | --- | --- | --- | --- | --- | --- |
| Without `freeN` | 1,763 | 203 | not asked | 1,700 | 58 | 5 |
| Without `valueClash` | 12,212 | 3,782 | 388 | not asked | – | – |

**The lists that the brief names:**

- **The 101 systems of E that pairs refute and step M13's limited elimination didn't**: all are answered by the table with their old multipliers, in both orders.
- **The twenty wins of the guards that step M15 lost when it added the equation**: all are found in stage 2. With this elimination 19 of them also have a sum with the equation. A:2812 at 0 stops there, so guards first is still the right order. It is the one request that a table without `freeN` leaves open and this path closes.

**The named requests**, in `M17Tests`:

| Request | Outcome |
| --- | --- |
| `pinned` at 1, both orders | excluded in stage 3, `[1, 1, 0, 2]` |
| `pinned` at 0, a result | kept, for every elimination and table (`pinned_zero`) |
| `pinned`, any result | open, though 1 is excluded |
| `chased` at 1, an old exact miss | excluded in stage 3, `[1, 1, 0, 1]` |
| `pinnedSum`, whose result is `a + b` | stage 3 not asked: the result isn't read |
| `pinnedOff`, `gap`: a rule off | its stage isn't asked |
| `round3` | closed in stage 2 for a value and for any result |

## 5. What stays open

Z3 looked for real multipliers, and for a result of each system. Each solution and each sum it gave was checked with exact arithmetic. That no whole-number solution exists rests on Z3 alone.

| Left open | Requests | A sum exists | Has a result | Only fractions satisfy it |
| --- | --- | --- | --- | --- |
| Values, A to C | 58 | 0 | 48 | 10 |
| Any result, A to C | 117 | 0 | 112 | 5 |
| Any result, E, ended | 140 | 0 | 100 | 40 |
| Any result, E, stopped | 93 | **76** | 10 | 7 |

- **Of the 45 requests that step M15 left open, 37 ask for a value that is a result**, so nothing can exclude it. The other eight, like the two that M15 closed by cases, have fractions only.
- **On these sets no search that ended missed a sum.** This is an observation from outside Lean, not a claim of completeness.
- **Requests that only fractions satisfy need whole-number reasoning**, such as the rounding of step M16. That was kept out.
- **All that a larger budget could gain is the 76 of E**, with five unknowns and many guards.

## 6. Costs

**Compiled**, in µs, for the open requests with `freeN` last:

| | Values, A to C | Any, A to C | Any, E |
| --- | --- | --- | --- |
| The table, median / most | 7,359 / 288,617 | 5,353 / 1,327,308 | 14,361 / 519,228 |
| Stage 2, median / most | 13 / 151 | 16 / 130 | 56 / 476 |
| Stage 3, median / most | 37 / 416 | – | – |
| All open requests: table, in ms | 15,735 | 7,668 | 19,228 |
| All open requests: stages 2 and 3, in ms | 71 | 6 | 48 |

**Repeated work**, on the same open requests for any result:

| Way to ask for a sum of the guards | A to C, in all | E, in all |
| --- | --- | --- |
| `afterTable` of step M14: the checker again with the finder inside | 4,617 ms | 12,503 ms |
| The finder with its pairs | 88 ms | 569 ms |
| **Stage 2, without the pairs** | **6 ms** | **48 ms** |

All three give the same sums. `afterTable` is the simplest to state but runs every rule of the table again, for 60 to 65% of the table's time. So **I withdraw it as the way to adopt step M14's proposal P1** and recommend stage 2.

**In the kernel**, in ms, one run each. The last column checks the multipliers alone.

| Request | Table | Pairs | Stage 2 | Stage 3 | Check |
| --- | --- | --- | --- | --- | --- |
| A:5016, any | 1,941 | 1,429 | 150 | – | 23 |
| A:2812, any, 161 combinations | 3,954 | 1,977 | 878 | – | 19 |
| A:13863 at 0 | 7,291 | 1,818 | 78 | 153 | 57 |
| A:6559 at 0, 450 combinations | 6,306 | 2,326 | 649 | 2,905 | 50 |
| A:13958 at 0, no sum, 355 combinations | 3,464 | 1,686 | 255 | 2,126 | – |
| B:11206 at 3 | 6,034 | 1,452 | 119 | – | 18 |
| E:3643, any, 499 combinations | 13,799 | 9,005 | 3,798 | – | 27 |
| E:7224, any, no sum, 455 combinations | 7,845 | 5,342 | 2,757 | – | – |
| E:5084, any, stopped after 430 | 12,935 | 9,896 | 2,543 | – | – |
| E:9721, any | 26,310 | 1,108 | 122 | – | – |

- **A combination costs about 6 to 8 ms in the kernel**, so a stage at its limit costs up to about 4 s.
- **Leaving out the pairs saves 0.6 to 9.9 s** a request in this sample.
- **All 1,508 new answers as theorems**, from the multipliers alone: 842 exclusions of a value with a median of 39 ms and at most 60, and 666 exclusions of every value with a median of 25 ms and at most 41. A wrong vector is refused. Whether a command may prove only this is the question of M19.

**Memory.** Every process had an address space of 6 GB, of which Lean's runtime reserves about 3 without using them. The peak in use was 78 to 105 MB.

**The largest systems**, at 500, one process each. "Alone" runs the elimination although the table answers:

| System | In the path | Elimination alone |
| --- | --- | --- |
| E:197 | answered by the table | stops after 247 combinations; the next step needs 9,759 |
| E:338 | has a result, so answered by the table | ends after 29 |
| E:341 | answered by the table | stops after 71; the next step needs 736 |
| E:4958 | answered by the table | stops after 68; the next step needs 740 |

Each took less than 0.2 s and 80 MB. The run without a limit was not tried.

## 7. Recommended limits

**500 rows, 500 combinations over all steps, numbers to 10^9, for each stage by itself.**

- **200 is enough for the guards on A to C but not for the equation**: it loses 13 requests, among them the three that step M15 needed a supplied vector for.
- **500 has no stop on A to C.** The most used there is 450 combinations, so the margin is small.
- **The budgets should stay apart.** A stop in stage 2 then doesn't keep stage 3 from its turn (`stop_then_sum`).

**When to give them up:** if real requests stop often, or if a kernel cost of up to about 8 s for a request that stays open is too much. A command that checks only the certificate avoids that cost where there is one.

## 8. Paths that this doesn't cover

The path is for `libXVChecker`, the command's own. These stay as they are:

- **A table with hints, or a supplied checker.** An open reply there is no evidence that the pairs failed, so stage 2 would need the whole finder. The types don't accept them.
- **Listing all rules that apply.** The old listing is kept and says nothing about the new sums.
- **A result that isn't one unknown or number**, such as `a + b`. The equation isn't read.
- **Rounding** (step M16).

## 9. Acceptance

| Brief | Evidence |
| --- | --- |
| 1. Old replies and certificates first | `both_status`, `both_old`, `bothAny_status`, `bothAny_old`; section 4 |
| 1. Guard sums, then the equation, on eligible requests | `both_noFree`, `both_noValue`; `M17Tests` |
| 1. An old exact miss reaches the experiment | `chased_one`; 23 of 23 in section 4 |
| 1. Totality; any result never from one value | `Verdict.excl`; the type `AnyVerdict`, `pinned_any` |
| 1. Other paths named | section 8 |
| 2. The residuals at 200 and 500, checked in Lean on rebuilt rows | section 3; `scripts/m17/Measure.lean residual` |
| 2. The three supplied cases without vectors; the recorded outcomes | section 3; `found_12374`, `found_18771` |
| 3. The whole path, counts and requests, the 101, the twenty, 194 and 329 | section 4; `scripts/m17/summary.py`, `outcomes.tsv` |
| 3. Rules off, orders, `pinned`, `chased`, unread, a result | section 4; `M17Tests` |
| 4. Compiled and kernel time, pairs, memory, worst stops | section 6 |
| 4. Summary, replay, limits, reasons to abandon | `outcomes.tsv`, `Replay.lean`, `M17Tests`; section 7 |

**Difference from the brief:** none in what was asked. In stage 2 the finder of step M14 is used without its pairs, with a proof that this changes no reply.

## 10. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Adopt stages 2 and 3 in the command, with the limits of section 7**, once M18 has settled what an open reply says. It changes which requests are answered, so it needs Tim's decision. It replaces P1 of step M14. |
| P2 | **Don't call an open reply exact if stage 3 could still be asked.** 22 of the 23 exact misses here are excluded by a sum. |
| P3 | **Prove the certificate in the kernel, not the search**, if M19 finds a statement that allows it: 60 ms or less against seconds. |

## 11. Checks and trusted inputs

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `scripts/m17/run.sh`, `Replay.lean` and `unanswered.py`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, the import job, and the self-tests and type check of the integration scripts, none of which this step touches.

**To repeat the measurement:** `lake build`, then `scripts/m17/run.sh DIR` (3 minutes), `python3 scripts/m17/kernel.py DIR` (5 minutes), and `lake env lean -j1 Replay.lean` in `scripts/m17` (1 minute). `run.sh` fails if an outcome differs from `outcomes.tsv`. `python3 scripts/m17/unanswered.py DIR` needs Z3.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M17Tests`. No hole, choice or audit exception.

| Kind of claim | Rests on |
| --- | --- |
| The theorems of section 2, for all programs | Lean's kernel |
| The tests, and the 1,508 replayed answers | Lean's kernel, on the systems as `scripts/m14` generates them |
| Counts, compiled times and memory | Lean's compiler and `scripts/m17` |
| Section 5 | Z3 where it says "none"; exact arithmetic in Python for the rest |

**Open:** whether elimination is complete for sums, which no theorem here says; and whether real requests look like the generated ones, on which the limits were chosen.
