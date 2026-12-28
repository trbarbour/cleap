# CA31 review and recommendations for CA32

[Dispatch](TASK-AGDA-CA32.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Earlier review](REVIEW-AGDA-CA30.md)

[Main through #1312](https://github.com/trbarbour/cleap/tree/be9e3a710e05983cd126d2d6187236abf04083e6) contains #1259, CA31A–T, CAF18 and the seventh Agda study job. I also reviewed [#1313](https://github.com/trbarbour/cleap/pull/1313) separately at `fd895a2a`. All independent assignments use #1312.

**The guide’s example now has a convincing reason to try Certified.** Keep the existing default. Take the next step from agreement between implementations to a proof against the reader’s equation. For counting, use CA31R as the baseline and test whether more information can be extracted from the same intersections. For saved searches, prioritise what happens when callers run out of credit or release state.

## What a reader can try

[CA31A][CA31A] passed the actual connector problem through the generator. [Same](../agda/clients/CA31A/Same.agda) identifies one tree and proves ordered outcomes including repetitions and status for all bounds and fuel. For target 999, bounds 120 and 60, fuel 60, my medians from the samples were 7.17 ms certified, 254.33 installed Client and 449.27 guide search. This case cuts with no answers. The independent loop comparison only covers small bounds.

- Accept the proposed supply clarification at the next owner edit. Use the supply of the original search. The guide’s `ask` uses `left []`. A call with `[]` can give the same printed pairs while the proof fails.
- Keep the first tutorial short. Let [CAU1][CAU1] finish reopening the reader’s own search. Put the 21-line Certified example in an optional follow-on tested at a revision containing the client. The [guide](GETTING-STARTED-AGDA.md) pin predates it. Tim’s own first session remains unreported.
- A variable connector charge introduces a product. The ordinary fallback remains correct and accepts trivial evidence. That alone gives no evidence of pruning. Show readers how to inspect the offer. Defer a product extension while testing a finite family of fixed charges.

## When to probe

[CA31B][CA31B] settles from skipped work in one report. [CA31C][CA31C] distinguishes a witness, proved absence and an interrupted hunt. Only the witness licenses the shortcut on unresolved evidence. [CA31Q][CA31Q] combines them with exact outcomes even at zero probes. Prefer this combination for experiments. Keep automatic selection private.

For the long dependent cut, settling immediately took 328.38 ms, one probe 357.37 and two 40.77. On a small no-witness case two increased 23.3 to 26.9. Two works well when the useful path departs from the guide once. It has no general optimality claim. The [bound](../agda/clients/CA31Q/Bound.agda) counts ordinary nodes plus probe count times height in passed choices. It omits key lookup, solver work and optional small deciding searches. Charge those separately before using it to promise a latency limit.

## Counting and weights

| Evidence | Recommendation |
| --- | --- |
| [CA31D][CA31D], [CA31E][CA31E], [CA31R][CA31R] | Use `three-first` for resumable counts. Its interval is contained in CA31E’s at corresponding checkpoints. Fresh replanning can widen a bound. [Splits](../agda/clients/CA31R/Splits.agda) preserves the best endpoints and unused credit across arbitrary grants. Use `upper-first` only where an earlier upper bound matters more. |
| [CA31F][CA31F] | Try the local containment sweep on expensive intersections. In the two-image family it reduced 780 solves to 58, yet slowed the eight-name case from 30 to 44 ms. Require CA31D’s stronger `Sound` invariant before composing. CA30R’s one-sided triple guarantee is insufficient for an upper discount. |
| [CA31P][CA31P] | Use known adjacency to choose questions. On 40 path blocks the upper endpoint reached 656 in 39 solves, while the lower was still 48. To close that gap cheaply, supply checked evidence of disjointness. A hint alone never supplies a count. |
| [CA31G][CA31G] | Keep the common visible weight check and restrict equality criteria to positive support. A hidden free name can double mass for the same visible tuple. Enumerating intersections took 21 seconds versus 0.27 for listing the union once. Test product weights on renamed intersections before using these bounds for speed. |

The [CA31R impossibility result](../agda/clients/CA31R/Right.agda) is decisive for the two parity families. Every single, pair and triple count agrees. Their unions have sizes seven and eight. A fourth-order question distinguishes them. This result concerns what the ledger can determine. A particular open interval can also reflect a weak rule for using available data.

### A discount using more neighbours

For each new image X, choose any subset of earlier images. Write Bᵢ = X ∩ Aᵢ for the overlap with a chosen image. The union of these overlaps has size at least

> sum of lower bounds for |Bᵢ| minus the sum over i < j of upper bounds for |Bᵢ ∩ Bⱼ|.

A tuple present r times contributes r − r(r−1)/2, at most one when present and zero otherwise. For natural arithmetic sum each side before truncated subtraction. Deduct the **largest** of zero, this discount and CA31D’s existing discount from |X|. Adding competing discounts would count the same overlap twice. A safe high estimate for an unknown triple is the minimum of its pair highs. A certified zero between two earlier images suffices.

With full pair and triple data, taking all earlier images is exact if every tuple occurs in at most three images overall, since the last occurrence then has at most two earlier ones. In particular a grid with disjoint rows and disjoint columns can benefit where CA31D only credits two crossings. This gives a concrete target in the 20-by-20 example where the earlier upper bound was 2,502 for 2,160 tuples.

I checked all 1,048,576 ordered families of five subsets of a four-element universe, using fixed insertion order and exact counts. The best one-or-two rule was exact in 1,035,952 families. Taking the better of that and the all-earlier sum tightened 11,040 and was exact in 1,046,992. Neither underestimated. These are finite checks. CA32D should prove the general claim and report the cost of obtaining the triple highs.

## Selection, identity and saved work

- [CA31H][CA31H] and [CA31T][CA31T] favour one split index and chunks of 16 for mixed long lists. Keep a whole batch for close ranks when memory allows. With 512 blocks and clustered rows, retaining halves took 98.3 ms versus 193 with one index. Unbounded retention is risky on scattered requests. Bound the retained levels and measure actual residency.
- [Bridge](../agda/clients/CA31T/Bridge.agda) gives a matching search state for a successful rank. It does **not** equate positions. A request can name an undrawn key or order keys differently. Continue from the matched state. [CA31I][CA31I] supports keeping that state in process. Rebuilding from a place can cost more time and memory. Bind a portable place to the plan interpretation, initial decisions and fuel.
- [CA31J][CA31J] cuts 255 code checks to one, reducing 45 ms to 10. Use it privately for many small grants. [Exact](../agda/clients/CA31J/Exact.agda) qualifies the headline equivalence. For an empty batch with a wrong code the batch refuses, while individual demands never check. Prefer validation at entry and document the exception.
- [CA31O][CA31O] justifies checking each page as it arrives at fixed fuel. An invalid middle flag can disappear on joining. Preserve validated prefixes, stop on a zero grant and begin a new sequence when fuel changes.
- [CA31M][CA31M] removes the redundant calculation and keeps CA30S’s accounting. The 1,000 single-step pages fell from 55.33 to 41.81 ms. A ready search at T needs T free to release the starting state safely. Repeating a declined request without changing resources cannot help. Test migration to a funded desk and keep the public Saved API unchanged.
- [CA31N][CA31N] supports keeping nothing for first-pair demand and trying deferred preparation for repeated full reads. Twelve keys covered 8,191 visits in one case. A key limit alone cannot bound retained tree work. Require a node budget and a measured residency comparison before considering installation.

## The table repair and CI

[CA31K][CA31K] maintains the charge, [CA31L][CA31L] shares extensions among forks and [CA31S][CA31S] combines them. Prefer L for one family and S for many families or frequent clears. Separate opens do not establish shared origin. Keep the scan as the specification.

**Support #1313 after its checks.** The [proposed table](https://github.com/trbarbour/cleap/blob/fd895a2a661b761e7e318f965f5476d37ab63585/agda/clients/CA31K/Table.agda) matches the total before emitting the next history cell. The two branches preserve its value. This addresses deferred updates retaining old session lists under replies-only demand. At 1,024 slots the repair reports 13.48 MB down to 1.41 versus 1.36 scanning. Extensional equality does not establish GHC residency. Retain that history and a charge-reading control on future compiler changes. Leave the repair with its owner.

[CAF18][CAF18] recommended a decision before roughly 2,800 files. #1262 already moved to seven study jobs with the same 30-minute timeout. [Integration log §3.26](integration/merge-log.md) reports recent slowest jobs of 20–23 minutes, with the slowest shard varying. Keep seven pending observation. All ten groups passed on the first run. Median first-ready to landing was 40 minutes. Avoid chains of dependent branches and keep the integrator running through completion.

## Evidence checked

I reviewed reports and traces, inspected selected Agda sources and recalculated seven-round medians for 479 groups from A, D, M, Q, R, S and T, excluding warm-ups. I ran the finite enumeration above. Agda checks and compiled measurements are from the reports. I did not rebuild or rerun benchmarks.

[CA31A]: reports/REPORT-CA31A.md
[CA31B]: reports/REPORT-CA31B.md
[CA31C]: reports/REPORT-CA31C.md
[CA31D]: reports/REPORT-CA31D.md
[CA31E]: reports/REPORT-CA31E.md
[CA31F]: reports/REPORT-CA31F.md
[CA31G]: reports/REPORT-CA31G.md
[CA31H]: reports/REPORT-CA31H.md
[CA31I]: reports/REPORT-CA31I.md
[CA31J]: reports/REPORT-CA31J.md
[CA31K]: reports/REPORT-CA31K.md
[CA31L]: reports/REPORT-CA31L.md
[CA31M]: reports/REPORT-CA31M.md
[CA31N]: reports/REPORT-CA31N.md
[CA31O]: reports/REPORT-CA31O.md
[CA31P]: reports/REPORT-CA31P.md
[CA31Q]: reports/REPORT-CA31Q.md
[CA31R]: reports/REPORT-CA31R.md
[CA31S]: reports/REPORT-CA31S.md
[CA31T]: reports/REPORT-CA31T.md
[CAF18]: reports/REPORT-CAF18.md
[CAU1]: reports/REPORT-CAU1.md
