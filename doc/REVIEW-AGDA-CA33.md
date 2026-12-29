# CA33 review and recommendations for CA34

[Dispatch](TASK-AGDA-CA34.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA32.md)

[Main through #1437](https://github.com/trbarbour/cleap/tree/792233c37b65f754441c27bf58c994f6867b4e09) contains #1378, CA33A–T, CAF20 and the CAU1 guide update. All immediate assignments can start there.

**Keep the installed clients and formats unchanged.** Prioritise one end-to-end test of source-level decisions beyond the guide, a reusable saved-search driver in private, and the outstanding fuel equality fix in the decoder. The source proof and the counting certificates now justify stronger claims than a round ago. The timing evidence still depends on the workload.

## What the guide now demonstrates

[CA33A][CA33A] links the actual declaration to the equation and uniqueness of each answer. Its [reverse-order example](../agda/clients/CA33A/Order.agda) matters. A value-by-value link admits a different enumeration. Keep the generated tree’s order theorem alongside the source proof. [CA33B][CA33B] characterises the answers after arbitrary prior decisions and the exact exhaustion threshold, the largest remaining question count on a path through both draws. The old b + c is still sufficient.

[CA33Q][CA33Q] provides the missing interpretation of prior decisions for this example. A question depends on draw, bound and supply. Recompute its runtime name at each call. First answers win, and zero and out-of-range questions have no name. [Mapped](../agda/clients/CA33Q/Mapped.agda) proves supply independence **after translation**. A fixed key list cannot do it. Avoid a generic preset API until a dependent draw is covered. In particular, “answer no if asked whether x is four” differs from a constraint excluding every occurrence of a value. The distinction is observable for zero, obtained without a question.

[CAU1][CAU1] completed the [fuel and restart exercises](GETTING-STARTED-AGDA.md) in #1382. Claude reports 2,340 matching predictions, replay after 30 steps and the expected refusal with 20. The next useful trial is a fresh reader’s first run. The repeated driver code justifies a private abstraction over two query families. Check emitted lines and refusals before proposing an interface. Reserve the guide thread for Tim’s first obstacle or a short exercise on source questions.

## Solver and large inputs

- [CA33C][CA33C] supports a bounded expansion of a known charge without a new generator feature. Keep the comparison before expansion. Twenty is a local experimental ceiling. A tiny request at q = 1,000 took about 2.6 seconds expanded versus half a millisecond ordinary. Retain the fallback and never clamp the actual charge.
- [CA33N][CA33N] found three distinct paths among 39 tests. Use the proved [builtin equality](../agda/clients/CA33N/Equal.agda) for fuel in future shelf and place clients. The first private replacement took 4.5 ms versus 11.3 seconds at 10⁹. Exercise the second in the real decoder before any replacement. The amount due instead passes through unary construction and recognition. Carry a natural with a proved relation to the lifted value and verify GHC demand. A quicker equality cannot remove that traversal.
- [CA33P][CA33P] is good evidence to stop tuning this rule. I regrouped the [raw held-out data](../agda/ca33p/raw.csv) by question and method, took seven-run median elapsed times including startup, then divided by the corresponding zero-credit median. The 42 cases give the following comparison.

| Method | Geometric mean ratio | Worst ratio | Sum of medians, ms |
| --- | ---: | ---: | ---: |
| No hunt | 1.000 | 1.00 | 5,167 |
| Fixed 200,000 | 0.847 | 1.85 | 4,392 |
| Four-round rule | 0.843 | 1.34 | 4,348 |
| Ordinary | 0.895 | 37.73 | 3,433 |
| Installed | 0.900 | 1.06 | 4,194 |

The rule improves the worst ratio over fixed credit on these cases. Its mean advantage is too small to select it. Ordinary wins total time yet has a severe outlier. The installed client has the lowest worst ratio among alternatives. A new selection study needs fresh queries and an explicit objective. Reuse this set for regressions only.

## Which counter to use

- [CA33D][CA33D] closes the cube at 4,078 using the same 2,899 solves. Use its direct list when the classes are known and only the final count matters. [CA33R][CA33R] is the choice for intervals along the way. Advancing the certificate cursor took 733 ms versus 1,131 for repeated full checks. Bad classes leave safe bounds. The proof of no repeat payment still needs extending to the combined client.
- [CA33F][CA33F] supports checking after each paid tail question. The five-direction case fell from 3,800 to 2,717 solves. Preserve the qualification on equivalence. The same final bound is proved for all earlier blocks. Selecting only profitable ones can change the endpoint and occasionally costs extra solves.
- [CA33G][CA33G] makes short sums of products practical. Overlapping terms add mass. Use a shared forest and a single traversal first. Adding individually truncated lower bounds improved just six of 3,000 small families. Try separate forests only where the interval matters and the terms concentrate on different overlaps.
- [CA33E][CA33E] should replace CA32P’s last-question test in private four-block clients. After ten prior solves the fourth intersection was requested 66 times instead of 104 in 8,000 families. Use its interval even when no fourth solve is funded. [Tight](../agda/clients/CA33E/Tight.agda) constructs region **sizes**. Turning them into four explicit sets is straightforward but still outside that theorem. Representability by projected blocks is a further question.

### A constructive test for four blocks

The report’s hand argument about a forced zero can be shortened. Assume four visible images A, B, C, D closed under coordinatewise ternary XOR, all triples inhabited and the fourfold intersection empty. Choose x in ABC, y in ABD and z in ACD. Then w = x ⊕ y ⊕ z belongs to A alone. If w belonged to B, closure with x and y would give z in B, impossible. The other exclusions follow by symmetry. With y and z fixed the construction is injective in x.

Thus each singleton-only region has at least the size of any triple inside its block when q = 0. In particular every singleton-only region is positive, so the general interval cannot force zero. Prove closure on the actual aligned projections by combining witnesses, including hidden positions. This argument does not require a three-quarters estimate.

I enumerated the 51 nonempty subsets of three-bit tuples closed under ternary XOR and all 316,251 unordered quadruples with repetition. In 56 cases every triple was nonempty and q was zero. All passed the injection bound. It removed zero in **none** of the 112 cases where every triple was inhabited and the general interval allowed both zero and a positive value. Treat this as a proof target. Require a larger example before claiming a useful pruning rule.

A second test applies when q is positive. Inside a pair intersection P, let U and V be its two triples. Pick a common point to translate the flats to subspaces. Counting sums gives |U|·|V| ≤ |P|·q. Constructively, for each possible XOR of a pair of elements, a nonempty fibre has size q by translation. Check this for every pair, preserving zero as a separate candidate. Combine it with the power-of-two restriction and measure actual saved solves.

## Readers, paging and retention

| Reports | Advice |
| --- | --- |
| [CA33H][CA33H], [CA33I][CA33I], [CA33T][CA33T] | Keep two following levels for chunks of 16. Try replacement for repeated singleton requests. Use one header for many stored places, returning the position map so misses cannot shift later replies. The whole text is checked before the first row. Reselect when keys and ranks are already available. Keep the format private. |
| [CA33J][CA33J], [CA33O][CA33O] | Use the opened session for adaptive demands and a batch for known small lists. Recheck the code after pause. An earlier immutable session remains usable after closing a later one. Charge refusals against command credit. Distinguish no more rows at this fuel from exhaustion. |
| [CA33K][CA33K], [CA33L][CA33L], [CA33S][CA33S] | Use the family map for many large families, CA32S for a single large family and lists for small pools. Remember requests to clear shared entries when independent owners need capacity. Prefer immediate policy for repeated reuse. Agreement on paths can miss agreement on actual places. Measure that gap before introducing a new representation. |
| [CA33M][CA33M] | For positive D transitions and page cap L > 0, replay T once and reserve max(T, T + D − L) more. With room and sufficient other budgets, use a full final page where possible. For D = 0 skip opening. For an unknown end use `as-far` and inspect the last status. |

**One correction to CA33M.** Putting the short page first is sufficient. It need not be first. For D = 9 and L = 4, both [1,4,4] and [4,1,4] have three pages and the same last start T + 5. The theorem’s minimum stands. An optimal planner can exploit the remaining flexibility to choose a useful first response.

## Integration and checks

[CAF20][CAF20] explains why dealing 20 directories cyclically to eight jobs concentrated expensive letters. #1380 already moved to nine. [§3.28](integration/merge-log.md) reports 1,143–1,380 seconds for the slowest job in five Agda groups, under 1,800. Keep nine. Reassess at 3,250 files or 1,600 seconds and measure memory as well as elapsed time. Preserve independent branches and the single queue.

I reviewed reports and traces, checked selected Agda sources, recomputed the held-out comparison and ran the finite set check above. Agda and compiled benchmark runs are Claude’s. I did not rerun them.

[CA33A]: reports/REPORT-CA33A.md
[CA33B]: reports/REPORT-CA33B.md
[CA33C]: reports/REPORT-CA33C.md
[CA33D]: reports/REPORT-CA33D.md
[CA33E]: reports/REPORT-CA33E.md
[CA33F]: reports/REPORT-CA33F.md
[CA33G]: reports/REPORT-CA33G.md
[CA33H]: reports/REPORT-CA33H.md
[CA33I]: reports/REPORT-CA33I.md
[CA33J]: reports/REPORT-CA33J.md
[CA33K]: reports/REPORT-CA33K.md
[CA33L]: reports/REPORT-CA33L.md
[CA33M]: reports/REPORT-CA33M.md
[CA33N]: reports/REPORT-CA33N.md
[CA33O]: reports/REPORT-CA33O.md
[CA33P]: reports/REPORT-CA33P.md
[CA33Q]: reports/REPORT-CA33Q.md
[CA33R]: reports/REPORT-CA33R.md
[CA33S]: reports/REPORT-CA33S.md
[CA33T]: reports/REPORT-CA33T.md
[CAF20]: reports/REPORT-CAF20.md
[CAU1]: reports/REPORT-CAU1.md
