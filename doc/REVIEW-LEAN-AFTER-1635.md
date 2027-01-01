# Independent Lean review after #1635

1 January 2027 · [Inspected main through #1699](https://github.com/trbarbour/cleap/tree/ee6f58ca95016c5ff6ebb078d4919f7ee78657e3) · [Assignments](TASK-LEAN-AFTER-1635.md#dispatch) · [Handover](HANDOVER-LEAN.md)

All 21 [previous briefs](TASK-LEAN-AFTER-1570.md) have results. M208 is in [M198A §2](reports/REPORT-M198A.md) and its [trace](trace/M198A.md). M214 came in with #1649. [M206A #1700](https://github.com/trbarbour/cleap/pull/1700) opened during review. Preserve local assignments. Advice here grants no approvals.

## Decisions and the first session

Tim's choices landed. Keep [M199A](reports/REPORT-M199A.md) (#1636) tightening integer guards before the repair search, [M198A](reports/REPORT-M198A.md) (#1643) giving full reasons by default, [M197A](reports/REPORT-M197A.md) (#1648) checking late witnesses, [M214A](reports/REPORT-M214A.md) (#1649) explaining sums on request, [M203A](reports/REPORT-M203A.md) (#1653) checking evidence in the kernel and [M211A](reports/REPORT-M211A.md) (#1698) extending both readings. These supersede earlier recommendations where they differ. I found no comparable adoption of M200. Keep a user-fixed first input experimental pending direction.

Use [LU12](../scripts/lu12/OWN.md) at #1699. Its [report §5](reports/REPORT-LU12.md) supersedes the warnings about two examples in M211A. All 78 scripted steps reportedly agree. A human trial remains open. Ask a reader to predict what a partial repair promises before trying it.

## Checking evidence

**Support Tim’s choice of M206 mixed. Keep the timing question open.** [M206](reports/REPORT-M206.md) repairs all seven early regressions against the pre-M203A version. The kernel [equalities](../Cleap/Bridge/M206Lazy.lean) cover value and any-result checks. They justify changing evaluation order for a completed check. A changed cost can still turn a completed check into a stop. Reject the all-lazy version for now (1.086 on long valid evidence against 1.05). The mixed version uses direct lookup for 16 lines, then trees. First-line failures cost 0.759 and 0.820 of current time in two groups. Dense valid evidence costs 1.020.

The claim of no cost is too strong. Condition 4 failed on four last-line errors (100 days +156 ms, 110 days +154, 10 exams +148, 7 exams +104). Repeating three produced +63, −6 and −4 ms. A +267 ms self-comparison makes noise plausible for 10 exams but supplies no paired replacement. Repeat all four together, including 10 exams, under frozen rules. Retain the original misses, including [M203A](reports/REPORT-M203A.md). Keep the 100 ms rule. A persistent loss needs a separate decision.

[M207](reports/REPORT-M207.md) studied M203A alone. Keep the depth fallback. At ordinary depth the single sum fails first at 1,022 rows and the older check accepts it. The forecast below 128 failed at 152 for 300 days. No reason to raise the limit or retry heartbeat exhaustion on the 24 measured cases. The older path's higher cost there is empirical. Recheck the combined path and editor separately. Hovers consumed 4.3 of 9.2 seconds and are an observable feature.

**Pending separately.** Tim chose mixed on 1 January. [#1700 at edfc8587](https://github.com/trbarbour/cleap/blob/edfc858785ee7aec7983a005ae9ebe6b4c0dcec6/doc/reports/REPORT-M206A.md) reports first-line ratios 0.74 and 0.81 on the command and unchanged replies including 37 stops. Its four *different* initial misses (+140, +177, +271, +145 ms) fell to +13, +6, +31 and +3 over eight rounds. This supports scatter. The large 300-day comparison stopped before repeats (6.8 versus 5.6 s once). Complete that comparison as well. A single run cannot clear or establish a median regression. Leave adoption and integrated measurements with its owner.

## Repairs, search and explanations

- [M208 in M198A](../Cleap/Bridge/M198Gaps.lean) separates a working witness from nearest and impossible. Both strongest claims require valid parts, failure at the current input and no remaining gap in the direction. The plan must be present for nearest and absent for impossibility. [M211](reports/REPORT-M211.md) adds a particularly important case. When the table answers the original question and one alternative remains unread for repair, a readable branch can witness sufficiency. That alone cannot exclude a nearer value on the unread branch. [The second reading](../Cleap/Bridge/M211Each.lean) preserves derivability by value. Do not infer a correspondence of derivation counts or running times.
- M211A reproduced 840 complete repair lines out of 1,131 against 33 before. Its times come from the study. Of 125 losses over 100 ms, 117 improved the line, seven plain requests said the same and one still gave no repair (outside value 1 1, +109 ms). Investigate all eight. Keep the eight-alternative limit and test a restricted match privately.
- [M209](reports/REPORT-M209.md) proves lookup valid with its key. Only 32 of 11,804 questions repeat at command limits, three after stops. Defer caching. [M210](reports/REPORT-M210.md) decisively refutes the proposed skip. Six of 385 skips on held-out questions lose answers. The [five versus six divisions example](../Cleap/Tests/M210Tests.lean) disproves monotonicity. It leaves open a sufficient criterion based on completed work shared by the two runs.
- Keep M197A with the [M212](reports/REPORT-M212.md) losses as regression controls. On the constructed grid, 253 gains and three losses in 1,443 comparisons give no estimate of prevalence. A table can finish with the old allowance but miss by less than a single check share. [ran_share](../Cleap/Bridge/M212Fall.lean) bounds additional expenditure in the model. Even one heartbeat can matter at a threshold. A larger budget recovered those three answers in the experiment. This gives no general recovery theorem.
- [M213](reports/REPORT-M213.md) is useful conditional completeness. [Two.accepted](../Cleap/Bridge/M213Second.lean) assumes Two on tightened guards and Rounded for their rows, and produces rejection with evidence accepted on the written guards. Rounding both individual upper bounds to zero excludes x = y, x + y = 1. For x = y, x + y = 2z + 1 the rational family x = y = z + 1/2 escapes every finite individual upper bound. Prioritise the sum phase over a third identical round.
- [M214](reports/REPORT-M214.md) explains 329 of 352 recorded sums with evidence. For the remaining 23, a bound on a sum need not follow from separate lower bounds. For example a + b ≥ 3 allows either summand to be zero. Seek an explanation from the joint guard, checking its scope and coefficients on the original evidence. Preserve the opt-in cost record, including three added times above 100 ms.

## Seven fields

**Keep 6,400–6,427.** Read [REP197A.exact](../Cleap/Tests/REP197AJoin.lean) literally. Excluding the surviving tables is equivalent to every deciding family having length **at least** 6,401. The report's “need 6,401 exactly” risks implying a matching construction. That would need an upper bound too.

[REP191](reports/REPORT-REP191.md), [192](reports/REPORT-REP192.md), [193](reports/REPORT-REP193.md) and [194](reports/REPORT-REP194.md) supply the eleven rules. [195](reports/REPORT-REP195.md) requires the same word order across faces. [197](reports/REPORT-REP197.md) explains why testing the two conditions separately leaves 90 more patterns than a simultaneous choice. [196](reports/REPORT-REP196.md) removes five further patterns by the star obstruction. [197A](reports/REPORT-REP197A.md) discharges the rules and proves necessity of passing the filters. Passing them supplies no table.

**Keep two inventories.** The script reports 4,393 patterns in 325 classes. The [Lean check](../Cleap/Tests/REP197Check.lean) gates excludes on all four lengths ≥ 4. The predicted Lean remainder is 4,405, with a 12-pattern class to reconcile. Neither total is a Lean theorem. Do not discard the extra class when splitting a proof. Of the script classes, 241 have at least two common fields (11 already negative in REP196's experiment), 56 have one and 28 none. Use the 230 as a search target, preserving evidence for the 11. [REP198](reports/REPORT-REP198.md) proves 1,966 for one specific arrangement. Its 39 favourable cases out of 85 are a computational screen. A count of three tight faces does not identify their tables.

### Choosing local searches

I reran allowed, canon, fits and starry from the pinned scripts on all sorted seven-mask multisets. This reproduced 16,514 → 6,490 → 6,485 patterns (1,041 → 452 → 450 classes). I then counted the classes containing each free pair **before** the joint face test. Rows overlap. No REP152 table export is needed for this comparison.

| Lengths and intersection | Relative orders | After exchange | Classes reached |
| --- | ---: | ---: | ---: |
| 3,6,3 | 120 | 120 | 4 |
| 4,5,3 | 240 | 240 | 116 |
| 4,5,4 | 120 | 120 | 89 |
| 4,6,4 | 360 | 360 | 48 |
| 5,5,4 | 600 | 325 | 58 |
| 5,5,5 | 120 | 73 | 36 |
| 5,6,5 | 720 | 720 | 29 |
| 6,6,6 | 720 | 398 | 6 |

To reproduce, in [both.py](../scripts/rep197/both.py) take orders before joins, discard [starry](../scripts/rep197a/left.py), and count each key in free once per class. Fix the first word u to 0 through a−1. Enumerate length-b permutations v of a+b−k letters meeting u in k letters. Deduplicate label(u,v), and for equal lengths take the smaller of this and label(v,u). Before exchange the count is choose(a,k) times b!/(b−k)! by choosing shared letters and injecting them into slots. Exchange can fix a type, so halving blindly fails. Transport a result back to the original names before using it. These are relative orders, not solver runs or predicted eliminations.

A further necessary condition suggests a cheaper test. Let f count fields present in at least three words and t those in all four. Total incidences are at most 14 + f + t. A pair of lengths a,b forces at least a+b+6 incidences. Thus f+t ≥ a+b−8. With no common field, a 6,6 pair requires at least four single-omission faces. Try their joint restrictions before launching a 398-type search. Start with 4,5 and 5,5,5 for their reach and modest enumeration costs.

## Observations and integration

[REP199](reports/REPORT-REP199.md) refutes dropping Edged from held_unbalanced. A balanced constructed World neither exhibits a generated client nor gives two different pieces agreeing on nine tests. Keep the existing sufficient hypotheses. [REP200](reports/REPORT-REP200.md) gives generated text and agreement for callingDeep. [REP201](reports/REPORT-REP201.md) uses hand-written text. Join via deep_read and deep_follows, retaining the no-draw condition at the number's place. The 4 true, 8 false and 18 failed assignments are for numbers 0–3 with conditional worlds. They do not count all naturals.

[Log §3.32](integration/merge-log.md) records Tim restarting batches with a fresh count. Nine green batches took 214 queue minutes against an estimated 879 serially. Median readiness to landing was still 76.5 minutes. Follow [rule 5](CHECKS.md) including [I50](trace/I50.md). Keep documents separate. The [I47](trace/I47.md) repair and #1682/#1690 proof splits landed. Require the weekly second-kernel result before declaring the operational issue closed.

I checked reports, traces, selected theorem statements, command paths and controls, and ran the partial enumeration above. I did not rerun the full joint search, Lean builds, CI, second kernel, editor or timings. The measurement claims are the authors'.
