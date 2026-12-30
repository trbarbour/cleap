# Independent Lean review after #1508

30 December 2026 · [Main through #1569](https://github.com/trbarbour/cleap/tree/001d878051e87f7514eb0b44309bd2989dde4260) · [Dispatch](TASK-LEAN-AFTER-1508.md#dispatch) · [Handover](HANDOVER-LEAN.md)

All 21 assignments have results. The six command decisions in #1564–1569 are already Tim's and have landed. Keep them. My first priorities are the remaining unchecked positive witnesses, identifying the reason for a partial repair, and closing the gap between local views and actual tables. No change to defaults, trust or timing exceptions is proposed.

## Public commands

* [LU10](reports/REPORT-LU10.md) · [M188](reports/REPORT-M188.md) · [M188A](reports/REPORT-M188A.md) · [M189](reports/REPORT-M189.md) · [M189A](reports/REPORT-M189A.md) · Use the [live exercise](../scripts/lu10/FIX.md) over old transcripts. Fixing the result can change the nearest repair. At size 8, a box result of 3 needs size 18, although 6 and 10 both work for some result. M188A explicitly labels the fixed number. Its 47/121 additions over 100 ms are costs of an optional line. M189A improves 54 + 9 + 21 + 4 = **88 of 2,855 lines** across four cohorts with no recorded losses. The preservation theorem concerns one search. A newly successful search can send a direction on to another range, so retain the end-to-end checks.
* I independently summed the 35 named M189A losses over 100 ms. They total 8.46 s, with a 592 ms maximum. Twenty buy a better reply, leaving 15 without that benefit. Across all 224 hard commands the reported total rose from 151 to 154 s, with 22 gains over 100 ms. Keep the retry and target those 15 first. Do not estimate ordinary traffic from the deliberately difficult desks.
* [M190](reports/REPORT-M190.md) · [M190A](reports/REPORT-M190A.md) · [M193](reports/REPORT-M193.md) · [M193A](reports/REPORT-M193A.md) · A checked witness in a readable branch suffices. An unread branch blocks joint exclusion by this search. M190A gained 24/267, with ten losses above 100 ms, up to 233 ms. M193A's reserve saved all 13 stopped final checks at 20,000, with two slower successes (+475 and +305 ms). Its five-eighths bound assumes no overshoot. At that same limit 14 positive results were still discarded before checking in M193. Test a reserve for those with the table and interruptions included. Never report an unchecked witness.
* [M194](reports/REPORT-M194.md) · [M194A](reports/REPORT-M194A.md) · Keep the typed reasons and actual limits. The ten extra lower-budget exclusions in the adoption comparison came from M193A. A repair direction can involve several searches. Attribute a stop to the exact interval that still prevents a smaller change being ruled out.
* [M191](reports/REPORT-M191.md) · [M191A](reports/REPORT-M191A.md) · All 126 earlier choice gaps are covered. Keep the common exclusion restricted to the intersection. Evidence says less than the full truth in 201/281, safely. Prioritise the 66 sum-result requests over making the prose more categorical. The optional explanation cost 66 ms at the median, with one 111 ms case.
* [M192](reports/REPORT-M192.md) · Accept the recommendation to use M183 alone in any further conditional-repair prototype. The two readers agreed on 2,056 requests. Resetting reduction state reduced the count of large losses against M172 from fourteen to seven. Dispatching between readers saves on large cases but adds 5–10 ms elsewhere and another implementation to maintain. Keep the first edit explicit. Test choices and re-entry before proposing a public form.
* [M195](reports/REPORT-M195.md) · Keep direct reading. The fallback aggregate is now 0.999, as in the self-control. Preserve M176A's failed gates and this repeat's +122 ms median on 100 days. Only 12 ms was measured in the reader there. Attribution remains uncertain. Editor checks agreed at 2,477 sites. Move effort to the cost of checking long proofs.
* [M196](reports/REPORT-M196.md) · Use the sufficient condition of at most ten unknowns and guards combined, with each guard's absolute sum below 2^46. Infeasibility over nonnegative fractions **after exact integer bound tightening** suffices for the search to refute in round one. The theorem leaves parity after tightening, kernel acceptance of a lifted derivation and command time separate. Start with termination of `Tab.bound` and an independent proof of the lifting step.

## Seven fields

[REP169](reports/REPORT-REP169.md) · [REP170](reports/REPORT-REP170.md) · [REP171](reports/REPORT-REP171.md) · [REP172](reports/REPORT-REP172.md) · [REP173](reports/REPORT-REP173.md) · [REP174](reports/REPORT-REP174.md) · [REP175](reports/REPORT-REP175.md) · [REP175A](reports/REPORT-REP175A.md)

I checked [the joined statement](../Cleap/Tests/REP175AJoin.lean). Its `exact` is an equivalence for a **lower bound** of 6,401. The current interval is **6,400–6,427**. REP170's general uniqueness theorem for fewer than 2^t rows is useful independently. REP171 uses its own version and needs only a pair failure. REP174 turns matching global rows into words. REP172's exceptional common split is eliminated for actual tables by REP173. This still leaves three cases.

| Case | Evidence | Next move |
| --- | --- | --- |
| Four absent | 56 length combinations proved. 18,294 ordered-list patterns evaluated, 1,194 classes | Use the order in one-surplus faces and require compatible pair orders across faces. |
| Empty plus three absent | 189 patterns proved, 58 classes | Start here for a finite exclusion. Use overlapping empty-only faces and the ordered constraints on the next faces. |
| Broken | Compatible views can fail without any global words | [Mask reduction](NOTE-LEAN-1508-MASKS.md). Prove the reduction before eliminating survivors. Use both `five` and `lone` as controls. |

[REP176](reports/REPORT-REP176.md) · For the 929 fixed tails the kernel proves 1,055 replacements or more, hence 1,984 total. The 1,059 local optimum is script evidence. At 43 s per case, naively replaying 558 cases costs about 6.7 CPU hours. Try shared certificates on a small sample first. Search the 1,383 region independently, requiring changes outside the protected region if pursuing a global improvement.

## Equivalence and counting

* [REP177](reports/REPORT-REP177.md) · Use `Many₂` where proved for the two one-bit fields. It subsumes `Met₂`. Lean settles the 26 misses, the full seven-run census is script evidence. Keep ten elsewhere. The balanced ten-run tree fails `Held`. Test the structural constraint before adding weights or more environments.
* [REP178](reports/REPORT-REP178.md) · [REP179](reports/REPORT-REP179.md) · Preserve both fuel quantities. Fusion already differs at fuel one on an unknown pair. Keep `callingDeep_fails` as a regression against the old rule. For counting, use one tag per list position and only the draws it demands. Padding gave 15 solutions instead of four. State explicitly when repeated choices count separately. Next prove correspondence with generated paths.

## Integration and scope

[Round 3.30](integration/merge-log.md) covers #1506–1561. Median ready-to-land fell from 62 to 46 minutes, runner median stayed 33, and the queue peaked at 20. Keep bounded batches, the single integrator and I47's reduced concurrency. The sample predates the six adoptions. Leave CI changes to their owners.

This was a report and source review with independent arithmetic and mask enumeration. I did not rebuild Lean, rerun timings or promote experimental checks to theorems.
