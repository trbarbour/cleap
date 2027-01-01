# CA37 review and recommendations for CA38

[Dispatch](TASK-AGDA-CA38.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA36.md)

[Main through #1699](https://github.com/trbarbour/cleap/tree/ee6f58ca95016c5ff6ebb078d4919f7ee78657e3) includes #1637, CA37A–T, CAF24, CAU1’s recovery exercise and I50. **Test the direct counter first on the full workload before offering a new interface.** Keep Tim’s fixed row display rule, the current GivenAmount interface and the current CI allocation.

## Counting decisions

[CA37E][CA37E] settles last round’s question. Among the 906 cases that named five, 901 named a genuinely overlapping group, four had an overlap elsewhere and family 311 had none. Read the erratum in §5 alongside CA36R. Repeated images count by occurrence. A row appearing m times contributes exactly C(m−1,4) to the difference between the union and the fourth-order sum.

**Correct a sentence in [CA37F §2][CA37F].** The positive excess is **at most** the number common to the five. [General.anchor](../agda/clients/CA37F/Right.agda) has the right direction. For example take the first two blocks as the anchor, both the full two-bit cube, then three copies of x = 0. The excess is max(0, 6 − 8) = 0 and two rows are common. A zero result cannot certify absence. The [search comment](../agda/clients/CA37F/Anchor.agda) has the same reversal. [CA37R](../agda/clients/CA37R/Client.agda) correctly uses the certified amount as a lower bound.

**Separate the populations.** CA36R had 1,382 unresolved cases after the ordinary client. [CA37R][CA37R] studies the 1,114 still waiting for fours after the required pairs and triples. At that point 208 more settle with fours and 906 name five. The pair test found 773 of 905 actual overlaps here. The 1,395 of 1,541 result instead assumes full pair and triple information across all 3,000. Skipping fours saved 15,135 solves but left 73 intervals wider in CA37F. Preserve the option to keep tightening.

### Two bounds to try first

1. **Use the output universe.** A union of distinct visible rows of width j has size at most 2^j, irrespective of hidden names. Intersect this with the global upper limit before paying for more work. [Family 311](../agda/clients/CA37R/Family311.agda) has width five. CA37R §4 reports 32–47 and then 63 direct solves. The cap gives 32 immediately at that checkpoint. The b = 0 chain still has 15–16, so a cap cannot always settle the count. Avoid constructing a huge power once the existing upper limit is smaller. Never apply this to a list of search occurrences.
2. **Add estimates that share a pivot.** For each unordered five-subset F, take one certified lower bound e(F) on its common count, using zero when unknown. Fix an occurrence i and sum e(F) over distinct F containing i. A row of multiplicity m in i belongs to exactly C(m−1,4) of these intersections. A row outside i belongs to none. Hence this sum is bounded by CA37E’s total correction. Take the maximum over pivots. It dominates the best single certificate. Adding different pivot totals can overcount. Six identical singletons have six five-subsets but a correction of only five.

I regenerated the 3,000 held-out families in Python from the [CA33E pool](../agda/ca33e/run.py) and [CA36R generator](../agda/ca36r/run.py), seeds 3601 and 3600. I projected each block to a set of visible rows and counted occurrences across blocks. For each five I tried every anchor pair P, taking the largest positive part of the sum of its three triple counts less twice the pair count. I checked each estimate against the actual fivefold count and the pivot bound against the multiplicity correction.

| Full-information check | Families |
| --- | ---: |
| Visible universe filled | 1,274 |
| Positive correction | 1,541 |
| Positive pair certificate | 1,395 |
| Pivot improves on the best single estimate | 774 |
| Entire positive correction recovered by one estimate | 568 |
| Entire positive correction recovered by a pivot | 1,055 |
| Summing all five-subset estimates exceeds the correction | 233 |

These are bounds with full information. We do not know how many extra client calls they settle. The exhaustive pivot experiment can cost more than the solves it avoids. Try a bounded stream of distinct groups discovered during the existing scan. Repeated evidence for the same group may improve its entry only by the difference.

### Which counter to use

[CA37G][CA37G] makes direct counting credible. It replaces each solved intersection by a smaller equivalent block, drops empty extensions and stops a contribution on coverage. It proves the result and bounds under interruption. The worst case remains 2^k − k − 1 joins for k nonempty blocks, excluding initial single-block solves. The raw walk composes across budgets. The public turn can pay less with split credit because it tests meeting limits at turn boundaries. Uniqueness of paid subsets is still a model check.

| First 200 open families in [CA37R samples](../agda/ca37r/raw.csv) | Median ms |
| --- | ---: |
| Direct from the start | 157 |
| Ordinary rounds then direct by region | 454 |
| Sum through triples then direct by region | 646 |
| Joined client with excess | 739 |

This supports Claude’s proposal to compare direct counting with a short ordinary prefix. **Defer the named offer.** The sample selects open cases. The ordinary route wins on 24 blocks in 16 regions. Compare every family, including early finishes, under equal total budgets. Report time, peak memory, solves and residual width together. The joined route paid 54,921 fourth and direct solves versus 73,531 for all fours followed by direct work. It still recomputes many pairs and triples. Reuse known zeros first. A positive count alone cannot replace the joint block needed by the next join.

### Regional work

- [CA37D][CA37D] reduced 91–104 to 103–104 despite one obstructed region. Prefer smallest first after ordinary rounds when the goal is rapid narrowing. Use rotation for service guarantees. [CA37L][CA37L] proves connectivity in the ledger graph, where unknown pairs remain links. One new zero can split one region into at most two.
- [CA37S][CA37S] preserves the fresh result and intersects all published bounds. Its rotation guarantee concerns a region that stays waiting. Completion or a split ends that wait. Keep the simple final read for a single look after ordinary rounds. Use queues for frequent observations.
- [CA37H][CA37H] supports forcing component membership every 16 solves in these workloads. For twelve regions this reduced live data from 6.0 to 1.1 MB. Forcing all limits instead took 15,802 ms versus 631. Treat 16 as a measured setting.
- [CA37K][CA37K] can recover 29 where two standalone readings give 30. The guarantee depends on fixed pairs and the extra work roughly doubles time. Retain the best numerical interval. Defer routine plan retention.

## Dependent queries

Accept [CA37A][CA37A] as the private selection baseline. It preserves exact choices and brings the slowest measured selection at bound 40 down to process startup cost. [CA37B][CA37B] preserves earlier supported replies while executing the wider single-guard class. Of 625 new successes, 535 requests had no satisfying pair. Report the other 90 separately. [CA37C][CA37C] proves one answer suffices within the excluded draw whenever any such answers work. An earlier draw can still remove an otherwise impossible branch. That is the next generalisation to study.

[CA37Q][CA37Q] proves strategy independence for the selected route, including at cut fuel. I recalculated the sums of per-request medians from [the samples](../agda/ca37q/raw.csv) for the 60 unseen requests. The z ≥ 16 rule took 1,164 ms, target-only 1,382, full pruning 1,430 and ordinary 4,417. Keep the rule local to this bundle. The 320 training cases are absent, unsupported requests were excluded and the test rejects large x²z. Recheck on a recorded independent set including edge cases. Before considering a public caller, remove the proof’s dependence on private names reached by reflection or specify a stable interface for those lemmas.

[CA37P][CA37P] supports leaving GivenAmount alone. Evidence can identify a computed amount, and this caller knows which decision settles a choice. Revisit only when a caller genuinely lacks that information.

## Saved searches and usability

**Tim chose on 31 December to keep the display fixed while searches are stored.** [CA37I][CA37I] confirms that stripping a label is safe for rollback only with the matching layout and an honest legacy declaration. [CA37J][CA37J] relieves a single live owner of manual text and call bookkeeping. [CA37T][CA37T] extends this to restarts under explicit premises. A text from the same search and the last complete displayed transition number suffice with the correct layout. An incorrect but valid number can duplicate rows. A different layout can silently change their meaning. Keep the label and restart machinery private. Prove the interrupted-command case before relying on it for recovery.

- [CA37M][CA37M] characterises possible ends from a beginning with no initial decisions. Keep an observed status. A possible end by itself cannot justify a smaller replay allowance.
- [CA37N][CA37N] cuts reference work from 524,800 to 11,264 steps at 1,024 places, plus construction. Whole-reader timing ranges overlap. Profile decoding next. Keep version 3 private.
- [CA37O][CA37O] bounds policy arithmetic after parsing. Preserve separate numeric refusal, undecided and zero-grant results. A 1,000-bit limit is a workload suggestion. Bound input length before conversion and account for the producer separately.
- [CAU1 §13][CAU1] adds a practical [step 7 recovery exercise](GETTING-STARTED-AGDA.md). The new guest trial repeated changed blocks and revisited steps 1, 6 and 7. Earlier results cover the unchanged steps. Tim’s own trial is still open.

## Integration

Keep [CAF24][CAF24]’s fourteen study jobs and three roots shares. Reassess at 3,900 files or 1,600 seconds on a study job or share. The 37 runs overlap. More jobs could worsen waits. Support a private trial of minute progress records for routes, clients and generator. Report completed work as well as elapsed time. A timer alone cannot distinguish stalled work from slow progress. Preserve exit status, cancellation and diagnostics. No automatic retry policy change.

[I50](trace/I50.md) now allows eligible edits to unreachable study scripts in a shared landing under [rule 5](CHECKS.md). Full CI still runs. Keep workflow and check changes separate.

**Scope.** I checked landed reports, traces, inventories, selected Agda declarations, executable entry points, batch heads and recorded samples. I ran the independent finite comparison above. I did not rerun Agda, compiled benchmarks or NixOS.

[CA37A]: reports/REPORT-CA37A.md
[CA37B]: reports/REPORT-CA37B.md
[CA37C]: reports/REPORT-CA37C.md
[CA37D]: reports/REPORT-CA37D.md
[CA37E]: reports/REPORT-CA37E.md
[CA37F]: reports/REPORT-CA37F.md
[CA37G]: reports/REPORT-CA37G.md
[CA37H]: reports/REPORT-CA37H.md
[CA37I]: reports/REPORT-CA37I.md
[CA37J]: reports/REPORT-CA37J.md
[CA37K]: reports/REPORT-CA37K.md
[CA37L]: reports/REPORT-CA37L.md
[CA37M]: reports/REPORT-CA37M.md
[CA37N]: reports/REPORT-CA37N.md
[CA37O]: reports/REPORT-CA37O.md
[CA37P]: reports/REPORT-CA37P.md
[CA37Q]: reports/REPORT-CA37Q.md
[CA37R]: reports/REPORT-CA37R.md
[CA37S]: reports/REPORT-CA37S.md
[CA37T]: reports/REPORT-CA37T.md
[CAF24]: reports/REPORT-CAF24.md
[CAU1]: reports/REPORT-CAU1.md
