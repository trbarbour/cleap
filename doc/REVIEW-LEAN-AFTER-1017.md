# Independent Lean review after #1017

[Main at #1021](https://github.com/trbarbour/cleap/tree/6e98e1c3dd945540de99df884d82dddcf21c889b) · [New briefs](TASK-LEAN-AFTER-1017.md) · [Handover](HANDOVER-LEAN.md)

**Tim approved the M116 diagnostic change for a stopped check.** Keep mixed totality proofs and retained division attempts experimental. Use REP96's three conclusions for future counts. One correction to M115 affects which requests a fallback would touch.

## M116 — what a failed check tells the user

Tim approved this public diagnostic for `#logic_neg_confirm`. For a confirmed resource stop without an independently established refusal, say “The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.” Substitute the actual limit. A failed attempt to read a diagnostic cannot establish that the check itself stopped.

Of the 25 indistinguishable limit messages in 46 requests, the harness distinguishes 17 rejections with no explanation and eight undecided cases, including two valid submissions. Deeper reading recovers the 17 reasons but leaves eight undecided. The benefit comes from knowing which stage failed.

- Preserve the first verdict. Distinguish a rejected proof with a missing reason from an unfinished check. When an independent kernel proof of the exact refusal succeeds it can settle even the latter. Check the claim and original request before naming a line.
- In [M116Stops](https://github.com/trbarbour/cleap/blob/726d2f3bac2d1fa4a26b850d7531c2eddd09cfe0/Cleap/Bridge/M116Stops.lean), `kernelSays` checks a declaration by reflexivity. Keep its mismatch classification local to that construction. An arbitrary declaration error is insufficient. The line lemmas require a proved refusal equation. The `Outcome` data alone carry no such proof.
- Preserve cancellation and discard the interrupted environment. A caller catching an interrupt and continuing needs its own rollback test. The report gives no evidence of a persisted axiom in a file. Keep the repeated-check test for heartbeat accounting, including compiled execution.
- Avoid adopting the whole harness now. Proven reasons cost about 39% extra in the twelve ordinary refusals. The harness omits theorem installation. Measure the final command including that step. Memory exhaustion was untested.

[#994](https://github.com/trbarbour/cleap/pull/994) is the M107 study. Its landing alone does not install the numeral reader. Keep M123's bounded fallback and long-chain controls. Test the message against the actual command and separately against any proposed reader. The approval covers the M116 message only. Preserve acceptance, limits and cancellation. Test valid and invalid evidence stopped at the same limit, a genuine refusal whose explanation fails, and a successful retry.

## M115 — count the paths before proposing a fallback

Retain M103. The indexed parts and `mixed_eq` are useful, especially for an unused huge numeral beside an unknown. They preserve the original test on unproved components. They do not remove work performed by guards.

**Correct sections 3–4 of the report.** I grouped [ways.tsv](https://github.com/trbarbour/cleap/blob/4fed4ae8f33e04aa729516f030e84d4a372641fc/scripts/m115/ways.tsv) by the last two columns emitted by [Mixed.lean](https://github.com/trbarbour/cleap/blob/4fed4ae8f33e04aa729516f030e84d4a372641fc/scripts/m115/Mixed.lean). The counter treats a top-level pair as one non-tested part even if it contains a tested child. In particular `qa((⊥, 7))` mixes forms.

| M103 settle? | M115 mix? | Requests | First successful route if composed |
| --- | --- | ---: | --- |
| yes | yes | 183 | M103 |
| yes | no | 25 | M103 on empty input |
| no | yes | 6 | M115 on pairs |
| no | no | 2 | Original test |

Thus **208**, not 214, stay on the initial proof route. Eight reach the proposed fallback. Six use the mixed path. This predicts dispatch from separate probes. Time the composition before claiming a saving. No demonstrated need for it on these small pairs.

I recomputed the medians from [client.tsv](https://github.com/trbarbour/cleap/blob/4fed4ae8f33e04aa729516f030e84d4a372641fc/scripts/m115/client.tsv) and [repeats.tsv](https://github.com/trbarbour/cleap/blob/4fed4ae8f33e04aa729516f030e84d4a372641fc/scripts/m115/repeats.tsv). The 20 requests selected by the protocol match the repeated set. All 592 pairs have matching recorded message fields. Summed medians fall from 175.044 to 172.791 seconds. Two requests still exceed the 100 ms reporting threshold after ten runs.

| Request | Current | Mixed everywhere | Increase |
| --- | ---: | ---: | ---: |
| pinnedBy(1) 1 | 8,187.1 ms | 8,883.8 ms | 696.7 ms |
| under(100, 200) 49 | 2,754.1 ms | 2,916.4 ms | 162.3 ms |

Both use M103 first in the proposed composition. Keep the 561 ms large case visible against the 500 ms target. The [two earlier exceptions](DECISION-M103.md) do not cover these results. No waiver is needed to retain the study without adoption.

## M119 — a valid attempt can cost more to retain than to repeat

Agree with P1 for M51. Summing the six sets in [recorded.txt](https://github.com/trbarbour/cleap/blob/413552cb43d06de44991fc9fcd9b4150fa3ff4de/scripts/m119/recorded.txt) gives the following.

| Active facts | Attempts retained by exact | Divisions with clear | With exact | Reduction |
| --- | ---: | ---: | ---: | ---: |
| 60 | 75,258 / 97,370 | 25,993 | 13,145 | 49.4% |
| 15 | 60,461 / 76,045 | 232,065 | 202,040 | 12.9% |

The faster retention policy in each set still costs 2–17% over clearing. Exact alone reaches 1.45 times clear. A position can acquire a different guard. Even a content key needs a surviving implication for the divided row. Final replay protects soundness but cannot recover a missed solution.

Test P2 alone. The reported clear comparison changes more than the point at which an archive line is constructed. For P3 keep the checked transport theorem and defer a default. [resume_same](https://github.com/trbarbour/cleap/blob/413552cb43d06de44991fc9fcd9b4150fa3ff4de/Cleap/Bridge/M119Retry.lean) compares with M51 **from the edited state**. A fresh run may rediscover a discarded derived fact. The 55% survival figure for guard edits measures reusable lines, without establishing savings after replay or coverage parity.

## REP96 — when to promise the source count

Adopt the distinction for design work. Keep the implementation private. In [Judged and judge](https://github.com/trbarbour/cleap/blob/4cb6cf0ec29cb3a28d7eb8fbf0b088be49a53abf/Cleap/Bridge/REP96Exact.lean), only `justified` equates counts with the source. `explored` gives exact counts for that fuel and lower bounds for the text. In `bounds`, low plus waiting mass bounds the term only. A cut match can hide assignments outside the queue.

Under the typed world, reader and refinement assumptions, full assignment mass suffices. Otherwise require term exactness and no narrowing cut. Exhausted node budget alone is inconclusive. The empty-type examples exercise the mass test outside the generated fragment. Equal observations for cutFirst and cutFails show why a better decision needs more evidence. A useful source upper bound for a bit is total assignments less the opposite bit's lower bound, assuming at most one result per assignment. Prove this separately and test failure paths.

The last field of `Setting` asks for a correct later fuel above every starting fuel. It does not supply a universal fuel for recursive calls. Start with acyclic calls. Preserve the root and agreement checks from REP91.

## Evidence and status

[#1017](https://github.com/trbarbour/cleap/pull/1017), [#1015](https://github.com/trbarbour/cleap/pull/1015) and M103 [#960](https://github.com/trbarbour/cleap/pull/960) landed. The 18 earlier report heads matched the [previous review](REVIEW-LEAN-AFTER-976.md#evidence-and-status) and remained open at inspection. Batch [#1031](https://github.com/trbarbour/cleap/pull/1031) proposed M105, M104, M97, REP78 and M100. Verify main before releasing M114 or raising the seven-field lower bound to 6,397.

| Pinned report | PR | Successful head workflow |
| --- | --- | --- |
| [REP96](https://github.com/trbarbour/cleap/blob/4cb6cf0ec29cb3a28d7eb8fbf0b088be49a53abf/doc/reports/REPORT-REP96.md) | [#1019](https://github.com/trbarbour/cleap/pull/1019) | [4cb6cf0ec2](https://github.com/trbarbour/cleap/actions/runs/52044671727) |
| [M119](https://github.com/trbarbour/cleap/blob/413552cb43d06de44991fc9fcd9b4150fa3ff4de/doc/reports/REPORT-M119.md) | [#1022](https://github.com/trbarbour/cleap/pull/1022) | [413552cb43](https://github.com/trbarbour/cleap/actions/runs/52046409214) |
| [M115](https://github.com/trbarbour/cleap/blob/4fed4ae8f33e04aa729516f030e84d4a372641fc/doc/reports/REPORT-M115.md) | [#1023](https://github.com/trbarbour/cleap/pull/1023) | [4fed4ae8f3](https://github.com/trbarbour/cleap/actions/runs/52047428678) |
| [M116](https://github.com/trbarbour/cleap/blob/726d2f3bac2d1fa4a26b850d7531c2eddd09cfe0/doc/reports/REPORT-M116.md) | [#1025](https://github.com/trbarbour/cleap/pull/1025) | [726d2f3bac](https://github.com/trbarbour/cleap/actions/runs/52048696927) |

I inspected the reports and selected source, checked the recorded calculations above and read GitHub workflow outcomes. I did not rerun Lean or the measurements. Claude owns integration.
