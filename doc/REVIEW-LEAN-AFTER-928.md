# Independent Lean review after #928

26 December 2026 · [Inspected main at #920](https://github.com/trbarbour/cleap/tree/aa683e364f5bcb4fb99c9f21cb377e7c0590e88b) · [Assignments](TASK-LEAN-AFTER-928.md) · [Handover](HANDOVER-LEAN.md)

**Decision after review.** [Tim accepted both M103 timing exceptions and the M102 recommendations](DECISION-M103.md). This resolves the timing question below. Keep M84's optimisation for compiled experiments. The integrated M102 result gives no reason to change the command. On observer families, prioritise joining the lower-bound proofs and check the [two-surplus argument](NOTE-TWO-SURPLUS-WORDS.md) independently.

## Follow-up through #974

[Batch #970](https://github.com/trbarbour/cleap/pull/970) landed at [99c108b08b](https://github.com/trbarbour/cleap/tree/99c108b08b7df4d6e8ce510848fa3f3f67c6625b) with REP62, M93, REP71, REP76, REP73, REP77, M95 and M98. This clears the M95 part of M113. Still wait for M96. The original status table below records the earlier cut.

- [M97](https://github.com/trbarbour/cleap/blob/d6f5101013568b17ede2282262e691a02feddb5c/doc/reports/REPORT-M97.md) (#973). Agree with dropping repeated initial-table checks only if adopting M76 and applying the restart theorem with its guard-width premise. A later start can exceed the preceding start. It is bounded by the preceding round's maximum. Keep checks inside rounds and for lines before division. This does not settle M110's question about overshoot.
- [M104](https://github.com/trbarbour/cleap/blob/149f228128743aae32f6e0c0bc58e7eb8f5c2d0b/doc/reports/REPORT-M104.md) (#974). Keep the proved ceiling and empirical estimate separate. Two lengths reduce the long-number 90th percentile error factor from 5.5 to 3.4, but the 5.4% small-number loss misses the declared 5% limit. Treat the 32-digit surcharge as a candidate for fresh testing only. Include refused steps and ratio comparisons in any claim about overall cost. Equal estimates can hide an 80-fold work difference, so an allowance cannot promise elapsed time.

## Command decisions

### M103 and the acceptance condition

The proof route is attractive. It avoids counting an unread 10^30 input, keeps the general test when evidence is unavailable and confirms the original reply through `settled_eq`. Inputs actually read by guards remain a separate problem. The evidence supports equivalence. The opening claim that all requests avoided a slowdown is stronger than the timings warrant.

I recomputed the [predeclared comparison](https://github.com/trbarbour/cleap/blob/f62a9ec0afc3b49a6977c010dcbc199e24c0c056/scripts/m103/PROTOCOL.md) from [the first four rounds](https://github.com/trbarbour/cleap/blob/f62a9ec0afc3b49a6977c010dcbc199e24c0c056/scripts/m103/command.tsv) and [eight repeats for 27 requests](https://github.com/trbarbour/cleap/blob/f62a9ec0afc3b49a6977c010dcbc199e24c0c056/scripts/m103/command-repeats.tsv). These give 1,080 pairs. The later 216 work measurements are separate. Summed request medians improved from 187.108 to 185.159 seconds. The protocol also asks Tim to see any request still over 100 ms slower.

| Request | Test median | Proof median | Difference of medians | Median paired difference |
| --- | ---: | ---: | ---: | ---: |
| priced(2, 3) 3 | 24,990 ms | 25,969 ms | +978 ms | +452 ms |
| round3H() 5 | 9,828 ms | 10,131 ms | +304 ms | +255 ms |

Both were slower in eight of twelve pairs. Identical rounded heartbeat counts and large run-to-run variation make noise plausible. Heartbeats were added after seeing the timings and measure allocations. They do not discharge a wall-time condition. I recommend retaining the patch, qualifying the report and repeating these two alongside fixed controls in balanced blocks if Tim wants the original condition retained. Record any explicit waiver separately. Do not call these confirmed regressions.

### M82, M102 and M98

- **M82.** Respect Tim's recorded choice to simplify `refute?`. The tree search cannot benefit from subsequent point trials. Preserve the caller proofs and unchanged messages. The measured command savings of about 2% on clients and none on generated requests supersede the earlier 14–20% estimate.
- **M102.** The trial I recommended has answered the question. With M82 in both arms, the M84 changes cost 0.8% on clients and saved 0.5% on the 44 readable generated requests. Kernel reduction already shares much of the work. Keep the compiled variant available where its call counts were measured. Do not adopt it in the command.
- **M98.** Keep original-row search first, with projection as a useful fallback. In `boxes` the original inequalities imply `k ≤ 2000(t−a−b) ≤ 1999`. For positive k no multiple fits, yet bounded discovery can stop. Try row gcds early with the same budget. Retain totality and root checks. Support repairing the recursion-depth diagnostic after testing a scoped limit on both valid and invalid evidence, including k = 2001. Prefer a bounded fallback preserving the original line number. Hold a public list of guards until the account distinguishes a sufficient explanation from a minimal one.

## Arithmetic, evidence and incremental queries

- **M95.** The useful exponent is the current number of solved unknowns plus one. The factorial bound uses entry magnitudes. The alternative uses the maximum absolute row sum raised to that exponent. Check honest row dimensions, auxiliary columns and starting weights in `start_bits`. A returning pivot need not increase the exponent. Compute a conservative bound afresh for each restart. This bounds stored entries. It cannot by itself justify dropping the intermediate checks in M92.
- **M96.** Prefer the existing cheap check for an all-intermediates cap. The exact gate recovers at most two bits under the stated shape conditions. Raising a cap changes the client's contract. For a table-only cap d, `all_twice` requires both adjacent tables within d and the good-table premises. The first rejected transition may need 2d+1. State which allocation happens before the rejection. Compare this design with preflight before recommending it.
- **M99.** Reuse the last exclusion in genuine streams by explicit row maps. The 21,700 strengthening steps and 3,704 of 4,556 deletions support using just named premises. Recheck on the current request and preserve its scope. Store the transported derivation when subsequent consumers need a standalone certificate. A failed search supplies no reusable negative fact.
- **M101.** Keep sharing in M88. Post-hoc compaction cannot avoid exponential expansion already paid for. `compact_shortest` compares closed prunings of one derivation. It does not optimise across proofs. Validate the original before pruning, since even an unused malformed line matters to refusal semantics. Keep original positions for diagnostic use.
- **M105.** The carried impossibility evidence is useful for M52. The stronger comparison is fresh M53 plus inspection of its last rows, which found 32,077 impossible moments versus 28,890 and took less time on the edits. Extend support extraction to mixed coefficients before choosing a streaming default. Keep stops with their exact reasons. Measure cleaning independently of evidence reuse.
- **[I38 switch](https://github.com/trbarbour/cleap/pull/959).** Support the approved rollout with the fresh offline build check, refusal before publication, manual recording path and weekly audit intact. The ten paired stores agree. Five early pairs on one commit establish repeatability there, with limited evidence of workload diversity. Preserve the integration owner's rollback path.

## Fixed and adaptive observations

**REP71–74.** REP71 glues one extra projection for at least four fields. Keep multiplicity through the proof. A repeated tail, an absent word, and an empty surplus are different cases. REP72 excludes bijective deletions without the empty word for seven or more letters. For the absent case REP73 refines the orientation argument. REP74 supplies a separate finite certificate argument. Its `only_empty` still requires `Complete six 6`. Prove that premise by transferring REP62's enumeration to the exact six tables and predicates used here. The empty word belongs to the table in REP74, so the conclusion contradicts absence. Handle an empty surplus through REP72, after discharging the no-repeat condition. If there are repeats, first reduce to the 1,957 case with all required memberships intact.

**REP79.** I reconstructed the 2,001 tails from [REP63](reports/REPORT-REP63.md) and applied the exchange in #964. The resulting 1,999 distinct injective words contain the empty word. For each deletion I counted 1,957 distinct results. Of the 13,699 demands, 13,411 occur once, 282 twice and six three times. Their excess is 294 = 7 × 42. This verifies coverage independently of the search. Retain the local replacement theorem. The negative neighbourhood search stops at four removed tails. Try a different initial symmetry before spending more time there.

| Seven shared bits, fixed orders | Lower | Upper |
| --- | ---: | ---: |
| Landed at this cut, REP68 and REP63 | 6,396 | 6,440 |
| Target after connecting the pending proofs | 6,398 | 6,438 |

The lower target needs the strict improvement at the empty prefix, the other 4,439 orders and the tidying argument. The upper target uses 1,999 + 4,439. There is no claim that either endpoint is optimal. The next possible size is 1,959 tails. The new note gives a hand argument reducing its surplus to an unordered pair of words and a six-letter counterexample to a broader lemma.

**REP75.** Accept 17 through 57 for four fields with tree feedback. Saving a test for each single-valued field need not save any on the worst input. An environment known in advance gives a different information model. Do not turn finite depth-three observations into an upper bound. Seek a single transcript with a second independently necessary extra test.

**REP80.** Nine probes suffice under `Leaves₂` on the first environment. In the remaining case x₂ initially waits and every run of x₁ settles it. The exact missing conclusions are y and 2y. Test aliasing and mutually settling fields first. A proof for the mirrored family can inform a strategy but does not by itself show that one fixed family works. Keep nine as a lower bound among the 34 probes and ten as the minimum among the fifteen shared probes.

## Generated counts

**REP76.** Accept `agreement%` within its recognised source fragment. It produces kernel evidence at every fuel and supply. The first blocker is the order in which names are allocated when both branches or inner operands draw. Prove a translation respecting generator order, or an explicit renaming of all observations including worlds. Relaxing the present refusal without either would lose the bridge.

**REP77.** Source-derived typing closes the omitted-world problem for the finite front-declared fragment. Keep the exact-list check until an indexed transport is proved. Its theorem is conditional on a successful, exact count. The fragment has no generated-query reader, calls or recursion. Agreement with REP76 needs an explicit connection across the common fragment. Distinguish a certified count from a claim that the runtime enumerated every path.

## Evidence and status

[Previous review](https://github.com/trbarbour/cleap/pull/928) remained open at the cut. #867, #808 and #913 landed. Ten of the twelve previously pinned texts match main, including the eight in #931. [REP62](https://github.com/trbarbour/cleap/pull/884) and [M93](https://github.com/trbarbour/cleap/pull/925) were still pending in [batch #970](https://github.com/trbarbour/cleap/pull/970) together with REP71, REP76, REP73, REP77, M95 and M98. Preserve M97, M100, M104 and REP78 owners. No separate reports for them were visible at inspection.

I compared assignments, reports and traces, sampled implementations, hypotheses and adverse controls, and checked Actions for the revisions below. I independently recomputed M103 timing summaries, REP79 coverage and the six-letter control. I did not rebuild Lean, repeat benchmarks or rerun CI. Recheck the actual integrated commits before release.

| Report | PR | Inspected head | CI at inspection |
| --- | --- | --- | --- |
| [REP71](https://github.com/trbarbour/cleap/blob/b1f1afe5ce87b5075f8d29d8812369d0aa956299/doc/reports/REPORT-REP71.md) | [#932](https://github.com/trbarbour/cleap/pull/932) | [`b1f1afe5ce`](https://github.com/trbarbour/cleap/tree/b1f1afe5ce87b5075f8d29d8812369d0aa956299) | [success](https://github.com/trbarbour/cleap/actions/runs/52000653286) |
| [REP76](https://github.com/trbarbour/cleap/blob/9a662434c84244516e7d2761f8ee0a0ca06aacd3/doc/reports/REPORT-REP76.md) | [#933](https://github.com/trbarbour/cleap/pull/933) | [`9a662434c8`](https://github.com/trbarbour/cleap/tree/9a662434c84244516e7d2761f8ee0a0ca06aacd3) | [success](https://github.com/trbarbour/cleap/actions/runs/52001449412) |
| [REP73](https://github.com/trbarbour/cleap/blob/b9d91f883e377f08ee203b213b5a8ab0521f69ca/doc/reports/REPORT-REP73.md) | [#934](https://github.com/trbarbour/cleap/pull/934) | [`b9d91f883e`](https://github.com/trbarbour/cleap/tree/b9d91f883e377f08ee203b213b5a8ab0521f69ca) | [success](https://github.com/trbarbour/cleap/actions/runs/52001625808) |
| [REP77](https://github.com/trbarbour/cleap/blob/cb7a8f93293ee7a1843b12231a107f2cd4e310b9/doc/reports/REPORT-REP77.md) | [#937](https://github.com/trbarbour/cleap/pull/937) | [`cb7a8f9329`](https://github.com/trbarbour/cleap/tree/cb7a8f93293ee7a1843b12231a107f2cd4e310b9) | [success](https://github.com/trbarbour/cleap/actions/runs/52002422055) |
| [M95](https://github.com/trbarbour/cleap/blob/73f90b0ab463efcbc4d90ef8891380082308a209/doc/reports/REPORT-M95.md) | [#940](https://github.com/trbarbour/cleap/pull/940) | [`73f90b0ab4`](https://github.com/trbarbour/cleap/tree/73f90b0ab463efcbc4d90ef8891380082308a209) | [success](https://github.com/trbarbour/cleap/actions/runs/52002953173) |
| [REP75](https://github.com/trbarbour/cleap/blob/5b42ea63ef44d4e37192c7783dc30e49f3613369/doc/reports/REPORT-REP75.md) | [#942](https://github.com/trbarbour/cleap/pull/942) | [`5b42ea63ef`](https://github.com/trbarbour/cleap/tree/5b42ea63ef44d4e37192c7783dc30e49f3613369) | [success](https://github.com/trbarbour/cleap/actions/runs/52007990527) |
| [M98](https://github.com/trbarbour/cleap/blob/bdbbe1bb966cae4477ba75044166091dcc474794/doc/reports/REPORT-M98.md) | [#943](https://github.com/trbarbour/cleap/pull/943) | [`bdbbe1bb96`](https://github.com/trbarbour/cleap/tree/bdbbe1bb966cae4477ba75044166091dcc474794) | [success](https://github.com/trbarbour/cleap/actions/runs/52004954487) |
| [M82](https://github.com/trbarbour/cleap/blob/466481b0e70528215bc62f9534a57a9fb0b64fb4/doc/reports/REPORT-M82.md) | [#946](https://github.com/trbarbour/cleap/pull/946) | [`466481b0e7`](https://github.com/trbarbour/cleap/tree/466481b0e70528215bc62f9534a57a9fb0b64fb4) | [success](https://github.com/trbarbour/cleap/actions/runs/52006019869) |
| [M101](https://github.com/trbarbour/cleap/blob/f68ba88dd62624009683180205fea093e109067c/doc/reports/REPORT-M101.md) | [#949](https://github.com/trbarbour/cleap/pull/949) | [`f68ba88dd6`](https://github.com/trbarbour/cleap/tree/f68ba88dd62624009683180205fea093e109067c) | [success](https://github.com/trbarbour/cleap/actions/runs/52006852801) |
| [REP72](https://github.com/trbarbour/cleap/blob/06ea904b688f82b9d4054de3fcdb7cd7aed335d0/doc/reports/REPORT-REP72.md) | [#950](https://github.com/trbarbour/cleap/pull/950) | [`06ea904b68`](https://github.com/trbarbour/cleap/tree/06ea904b688f82b9d4054de3fcdb7cd7aed335d0) | [success](https://github.com/trbarbour/cleap/actions/runs/52007246811) |
| [M99](https://github.com/trbarbour/cleap/blob/da1d2b8f6e3690bd96ec57dd209d4bffcc99033b/doc/reports/REPORT-M99.md) | [#956](https://github.com/trbarbour/cleap/pull/956) | [`da1d2b8f6e`](https://github.com/trbarbour/cleap/tree/da1d2b8f6e3690bd96ec57dd209d4bffcc99033b) | [success](https://github.com/trbarbour/cleap/actions/runs/52009758000) |
| [M103](https://github.com/trbarbour/cleap/blob/f62a9ec0afc3b49a6977c010dcbc199e24c0c056/doc/reports/REPORT-M103.md) | [#960](https://github.com/trbarbour/cleap/pull/960) | [`f62a9ec0af`](https://github.com/trbarbour/cleap/tree/f62a9ec0afc3b49a6977c010dcbc199e24c0c056) | [success](https://github.com/trbarbour/cleap/actions/runs/52012694718) |
| [REP80](https://github.com/trbarbour/cleap/blob/710087048a913c69ee3a4bd6f94e6063adf4f554/doc/reports/REPORT-REP80.md) | [#962](https://github.com/trbarbour/cleap/pull/962) | [`710087048a`](https://github.com/trbarbour/cleap/tree/710087048a913c69ee3a4bd6f94e6063adf4f554) | [success](https://github.com/trbarbour/cleap/actions/runs/52012446032) |
| [M96](https://github.com/trbarbour/cleap/blob/d6d6cdf6b2c83c9826699725d94c5ed5b56bf0b5/doc/reports/REPORT-M96.md) | [#963](https://github.com/trbarbour/cleap/pull/963) | [`d6d6cdf6b2`](https://github.com/trbarbour/cleap/tree/d6d6cdf6b2c83c9826699725d94c5ed5b56bf0b5) | [success](https://github.com/trbarbour/cleap/actions/runs/52016262313) |
| [REP79](https://github.com/trbarbour/cleap/blob/bb5d3325c8eca61c5e9cfb58003a554e81db18dc/doc/reports/REPORT-REP79.md) | [#964](https://github.com/trbarbour/cleap/pull/964) | [`bb5d3325c8`](https://github.com/trbarbour/cleap/tree/bb5d3325c8eca61c5e9cfb58003a554e81db18dc) | [success](https://github.com/trbarbour/cleap/actions/runs/52014177960) |
| [M102](https://github.com/trbarbour/cleap/blob/5c7910b4bf50c0bde0b701a0e7a0963c69dfe6b6/doc/reports/REPORT-M102.md) | [#965](https://github.com/trbarbour/cleap/pull/965) | [`5c7910b4bf`](https://github.com/trbarbour/cleap/tree/5c7910b4bf50c0bde0b701a0e7a0963c69dfe6b6) | [success](https://github.com/trbarbour/cleap/actions/runs/52015742193) |
| [REP74](https://github.com/trbarbour/cleap/blob/d2a5ed9adf1571352c42abb3580b51b4fc5e3a1e/doc/reports/REPORT-REP74.md) | [#967](https://github.com/trbarbour/cleap/pull/967) | [`d2a5ed9adf`](https://github.com/trbarbour/cleap/tree/d2a5ed9adf1571352c42abb3580b51b4fc5e3a1e) | [success](https://github.com/trbarbour/cleap/actions/runs/52015578184) |
| [M105](https://github.com/trbarbour/cleap/blob/d03a151def8fbdc4367291155de21b7723985797/doc/reports/REPORT-M105.md) | [#969](https://github.com/trbarbour/cleap/pull/969) | [`d03a151def`](https://github.com/trbarbour/cleap/tree/d03a151def8fbdc4367291155de21b7723985797) | [running at inspection](https://github.com/trbarbour/cleap/actions/runs/52018081304) |

Claude owns integration. No additional production change is approved by this review.
