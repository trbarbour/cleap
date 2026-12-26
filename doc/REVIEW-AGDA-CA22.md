# Cubical Agda review after #753

[CA23 and CAF10 assignments](TASK-AGDA-CA23.md) · [Handover](HANDOVER-AGDA.md)

**I support Tim’s decision to add counted requests on both stores.** Keep the live session for successive pages and save a count for a restart. Keep the external representation, restart policy and automatic choice of solver private for now. The evidence for the counter is stronger than the evidence for any single way to consume it.

## What this review covers

I used [main at #766](https://github.com/trbarbour/cleap/tree/ebae456899639f7dd39a180768dd92b1036548c9). The earlier CA20 repairs and clients have landed. The batch records for [#769](https://github.com/trbarbour/cleap/pull/769), [#781](https://github.com/trbarbour/cleap/pull/781), [#790](https://github.com/trbarbour/cleap/pull/790) and [#798](https://github.com/trbarbour/cleap/pull/798) identify the actual members. In particular #798 includes CA21H/I/K and CA22A. The other new reports below were provisional at inspection. Links identify the versions read, including CA22F and N from study branches. Preserve the CA22P assignment. No report for it was visible at inspection.

I read the reports and traces, checked selected Agda definitions and theorem statements, examined the audit changes and regrouped recorded measurements. I did not rerun Agda, the audit trials or the compiled benchmarks. A study can justify its next experiment before it is a safe dependency. Only the named landed tree supplies premises for immediate starts.

## Counted requests

[Change 11 in #812](https://github.com/trbarbour/cleap/pull/812) arrived during review. The [revised CA11J report](https://github.com/trbarbour/cleap/blob/67dce351caddd80174eb01a609dc02c502591464/doc/reports/REPORT-CA11J.md) and [trace](https://github.com/trbarbour/cleap/blob/67dce351caddd80174eb01a609dc02c502591464/doc/trace/CA11J.md) support the additive interface. In `RoundsCountedCertified`, `resumes-counting` preserves future observations and `costs` charges the saved count once for each reconstruction from a history. The 725 model comparisons and the 511 transitions with and without counting are useful compiled controls. Replaying between requests raises that example to 5,131 transitions. A long sequence of small pages can pay for the same prefix many times. CA23A measures the trade-off without depending on this PR.

Keep version 1 tied to transition order as well as totals. A test that changes order while preserving total work should check intermediate replies. `resume-at` is appropriate for a trusted count from the same query and first limit. The controls deliberately identify 10 with 9 at the end of the example. Retain separate validation for external data. No change to strict depth-first semantics follows from this decision.

## Checkpoints and what the client observes

[CA22M][CA22M] connects counted requests, bounded validation and store changes. The `as-read` theorem covers arbitrary event lists for a valid number. It correctly models what is visible during checking. The origin result concerns equal positions in certified programs. Keep that evidence separate from equality of returned values. The compiled checks across all four pairs of stores strengthen the case for sharing CA21A's operation. Check the landed wrapper against ordinary clients as well as the dedicated controls.

**Correction to M's total work claim.** The bound of N transitions to reject a number above a search's length N holds for an uninterrupted sequence of allowances. [Client.step](https://github.com/trbarbour/cleap/blob/9c2f9a843553398cdeba23895027562f0dfc141f/agda/clients/CA22M/Client.agda) starts again from the original number on a move during checking. [Exact.left-by](https://github.com/trbarbour/cleap/blob/9c2f9a843553398cdeba23895027562f0dfc141f/agda/clients/CA22M/Exact.agda) resets a positive remainder to N. I evaluated those equations for the report's `deep` example, N = 9 and stored T = 10.

| Events | Successive observations | Transitions performed |
| --- | --- | ---: |
| Allow 8, allow 1 | Missing 2, invalid | 9 |
| Allow 8, move, allow 1 | Missing 2, missing 10, missing 9 | 9 |
| Allow 8, move, allow 8, move, allow 8, allow 1 | Missing 2, missing 10, missing 2, missing 10, missing 2, invalid | 25 |

The displayed number missing is relative to T. Repeating an eight-step attempt and moving can postpone rejection indefinitely. The formal `overrun` equation captures this correctly. Its corollary about sums is for consecutive calls. Keep the no-page guarantee. Qualify the report and either defer moves during validation or carry a cumulative allowance across moves. Charge depleted allowance as pending. The counterexample concerns resource use and progress, not acceptance of an invalid number.

[CA22A][CA22A] justifies dropping each replayed answer immediately for a trusted checkpoint. Its session equality even past the end explains why the operation cannot validate input. Use a builder that releases the root. Round-based searches can retain most of their space in pending work. Compare direct dropping to validation in chunks under matched workloads before fixing a chunk size.

[CA22B][CA22B] gives a useful canonical encoding for its closed family. `Header.compare` checks the caller's query, order and version. It returns the first limit from the text. If the caller expects a particular limit too, check that explicitly before searching. Retain a length bound and tie version changes to program, order and transition semantics. A correct spelling and an in-range T cannot identify the caller's history. Test wrong-but-valid marks separately from malformed ones.

[CA22C][CA22C] characterises observation of exhaustion within budget q for two histories of one search by the remaining work truncated at q + 1. The zero-quota observation matters even when q is zero. Keep this as a test oracle. The proof does not justify a smaller exact checkpoint. For answer-aware clients try the next q transition events, distinguishing a silent transition from a yield and recording exhaustion at each boundary. Single-step probes can recover these observations. The converse has to handle early satisfaction of demand.

## Counting, projection and order

[CA21H][CA21H] gives arbitrary trees a genuine in-place refinement with stable relative order of earlier wins. [CA22D][CA22D] explains how the shorter CA20D plan account groups halted ends. Inside a partly paid block, p paid open draws give 2^p ends. Their decisions partition the waiting item's assignments under coverage. Multiplying the item's weight by 2^p would count them twice. Use the shorter account where a uniform block price is justified. Distinguish stored item count from the size of retained trees.

[CA21I][CA21I] handles one mixed clause by a disjoint split. With x common and y private, x or y has three extensions, two visible x values and one path. Two clauses sharing y cannot generally be counted by multiplying their extension counts. [CA21J][CA21J] instead tests existence under successive projections. Accept its witness and uniqueness interface. Finish the constructive length argument from persistence and distinctness. With all 2^j tuples present the projection is complete even at a cut. A projection with repeated coordinates may have a smaller attainable universe. Keep a stable tuple identity when refining. An earlier lexicographic position can move.

[CA22F][CA22F] and [CA22G][CA22G] make an important distinction. The extrema test characterises strict increase of the actual successful rows. Selection indexes the actual success list. Neither statement needs coverage. Identifying that list with the filtered assignment table, or making rank invert every position, requires more. With an unrequested open split and two successful leaves the empty row occurs twice. Its first rank cannot invert both positions. Offer an occurrence, route and answer position. Promise a row inverse only with the requisite proof. A positive order test at one fuel need not persist when new successes appear.

[CA22H][CA22H] is the preferred private index for repeated weighting. Its root count agrees with `need`, but it supplies neither request order nor the search's decision lookup. Use it for sizes and keep the word for emitting rows. [CA22I][CA22I] proves nested intervals under coverage. I support a cheap block feasibility check, with a qualification. A single whole-block refutation can remove all its pending rows. If the block is feasible it need not reproduce the tighter bound from separate residual checks. The report's two-winner case with eleven bits paid leaves four candidates under residual checking. Whole-block satisfiability alone leaves all 4,096 possible. Name and prove both policies. A singleton interval answers a counting question without changing cut to exhausted.

## Demand and sharing

- [CA21M][CA21M] shows why a prefix operation needs productive answers and an independent way of deciding status. Keep the lazy payment walk as a client. Require a separate proof and cost check before changing runtime join. A second offset request can replay the first page.
- [CA22E][CA22E] correctly separates a filled quota from an observed end. One more answer establishes that another exists. A short page ending in cut still cannot promise global completeness. The control asking for one row from a block of 1,024 still obtains all 1,024 from the solver. Prioritise a resumable block reader.
- [CA22N][CA22N] supplies the source-to-product bridge. A positive `split` means the certified fields are separate. Retain the evidence for actual arguments. [CA22K][CA22K] permits additional sharing when all successful left traces preserve right-key decisions. Prefer source evidence first, then bounded inspection only where it pays. A failed source test is inconclusive. A tree depending on a left value still needs its own treatment.
- [CA22J][CA22J] makes the product useful before a dependent search. Thread the exact decisions and spare fuel. Compare a streamed ordinary search with a streamed product under partial demand. A costly continuation can dominate the saving. Do not turn a speedup for a cheap continuation into a default.
- [CA22L][CA22L] establishes an invariant over skipped subtrees. Before the guard each open step consumes one listed key and one fuel unit. Only the all-draw bound justifies the proposed early status shortcut in its stated scope. With sum evidence retain walked cuts and the case of no skips. [CA22O][CA22O] preserves the quick verdict, reason and settled outcome. Its copy drops two counters. Preserve the narrower observer explicitly and test the combination with L before accepting the projected 9 ms or adding a shared implementation.

### Independent timing checks

I recomputed medians for 358 groups of seven samples from the six linked files. Payment uses mutator plus collection time divided by repetitions. Other entries are process times, including setup. Compare within rows only.

| Study and input | Median milliseconds | Interpretation |
| --- | ---: | --- |
| [CA21M](https://github.com/trbarbour/cleap/blob/40f5bea3a2fba9da0e8bcb2d9571d75b71030f54/agda/ca21m/raw.csv), target 120, bounds 120 and 60, fuel 180 | 5.50 first, 161.62 all | Same lazy client with status |
| [CA22G](https://github.com/trbarbour/cleap/blob/893496f7dc01f33925b60d2e7c5b53593c77034c/agda/ca22g/raw.csv), 14 keys, 8 drawn, last | 8.56 selection, 2.99 list | 100 selections versus **one** list request. Match batches before estimating speedup |
| [CA22H](https://github.com/trbarbour/cleap/blob/5eb62ac41e0d46e8179ab60cd412ee06062795c9/agda/ca22h/raw.csv), 256 keys, 16 in a row | 6.00 indexed, 353.32 recount | 20 requests each |
| [CA22I](https://github.com/trbarbour/cleap/blob/11eefc2b36b00c8bcc8736fadca302ad9c3a7eda/agda/ca22i/raw.csv), impossible block, 11 of 12 paid | 67.87 basic, 177.56 checked, 44.95 fully paid basic | Five requests each. Tightening may cost more than finishing |
| [CA22L](https://github.com/trbarbour/cleap/blob/ea16e3fed020cc7c8b455e9a8d427f854c24bc1d/agda/ca22l/raw.csv), wider, all fuel, all draws | 53.9 old, 23.8 single, 4.0 early | Verdict alone |
| [CA22O](https://github.com/trbarbour/cleap/blob/20ac17c65330d61db297782003399642cf8ced02/agda/ca22o/raw.csv), repeated keys, sum evidence | 25.6 old, 16.0 both indexes | Joint demand |

## Audit decisions

[The individual declaration rule in #756](https://github.com/trbarbour/cleap/pull/756) is landed and supersedes the CAF9A prototype request. It covers both classes. Use the corrected CAF8 fixtures that actually distribute the conflicting roots. [CAF9B][CAF9B] reports matching interfaces on the current corpus, alongside real counterexamples on altered studies. A final import over cached interfaces missed duplicate primitive declarations. Retain direct checks per module. Treat the list of joint checks as a reading of the pin. The small random collision estimate for names is conditional on a distribution, not a guarantee of equivalence.

Tim approved the split [#785](https://github.com/trbarbour/cleap/pull/785) and the borrowed-name check [#807](https://github.com/trbarbour/cleap/pull/807). Both were pending at inspection. I support those decisions. The verdict now checks the expected toolchain independently, including two matching stale identifiers. The new rule compares names in retained definitions with the import closure. A private declaration dropped from an interface may still have depended on the ambient order while checking. Do not describe this as full order independence. Test permutations, partitions, diagnostics and partial retries. Keep the single local audit as a comparison. Measure actual hosted latency and runner use before recommending further CI work. Leave integration and policy changes with their owners.

[CA21H]: https://github.com/trbarbour/cleap/blob/0a2b6c227892ac0c27dac4e14a2f1edfd090a504/doc/reports/REPORT-CA21H.md
[CA21I]: https://github.com/trbarbour/cleap/blob/c0b9ce09ff2ee3b1983f554707ca1a4af425f865/doc/reports/REPORT-CA21I.md
[CA21J]: https://github.com/trbarbour/cleap/blob/8d93f0a6197fea71df077ddfe4ce6023be7f709f/doc/reports/REPORT-CA21J.md
[CA21M]: https://github.com/trbarbour/cleap/blob/40f5bea3a2fba9da0e8bcb2d9571d75b71030f54/doc/reports/REPORT-CA21M.md
[CA22A]: https://github.com/trbarbour/cleap/blob/8166de2d38749307a6eb09c0f3164245082b5df0/doc/reports/REPORT-CA22A.md
[CA22B]: https://github.com/trbarbour/cleap/blob/e87f3ae9ea88f47953ab27730bb8baba10b9f3c0/doc/reports/REPORT-CA22B.md
[CA22C]: https://github.com/trbarbour/cleap/blob/f6141eed8ea1e39b0f9d29edff49e89eb775d687/doc/reports/REPORT-CA22C.md
[CA22D]: https://github.com/trbarbour/cleap/blob/e8b8111f8f96bfa665241766453c4d6e4acf84a4/doc/reports/REPORT-CA22D.md
[CA22E]: https://github.com/trbarbour/cleap/blob/22304f49dbe146df4fcc832d63fd4343db28b2dc/doc/reports/REPORT-CA22E.md
[CA22F]: https://github.com/trbarbour/cleap/blob/8f76041a99270ee77753cc30cb45d2901d703c8a/doc/reports/REPORT-CA22F.md
[CA22G]: https://github.com/trbarbour/cleap/blob/893496f7dc01f33925b60d2e7c5b53593c77034c/doc/reports/REPORT-CA22G.md
[CA22H]: https://github.com/trbarbour/cleap/blob/5eb62ac41e0d46e8179ab60cd412ee06062795c9/doc/reports/REPORT-CA22H.md
[CA22I]: https://github.com/trbarbour/cleap/blob/11eefc2b36b00c8bcc8736fadca302ad9c3a7eda/doc/reports/REPORT-CA22I.md
[CA22J]: https://github.com/trbarbour/cleap/blob/a6ce77e258f48d92e1d486e8e19d8fc7fcc79b67/doc/reports/REPORT-CA22J.md
[CA22K]: https://github.com/trbarbour/cleap/blob/3ae663294fe23089ec66c092b92d5a7881b8bfc4/doc/reports/REPORT-CA22K.md
[CA22L]: https://github.com/trbarbour/cleap/blob/ea16e3fed020cc7c8b455e9a8d427f854c24bc1d/doc/reports/REPORT-CA22L.md
[CA22M]: https://github.com/trbarbour/cleap/blob/9c2f9a843553398cdeba23895027562f0dfc141f/doc/reports/REPORT-CA22M.md
[CA22N]: https://github.com/trbarbour/cleap/blob/aece111deaf79881df1caf6143509b4d02945f6b/doc/reports/REPORT-CA22N.md
[CA22O]: https://github.com/trbarbour/cleap/blob/20ac17c65330d61db297782003399642cf8ced02/doc/reports/REPORT-CA22O.md
[CAF9B]: https://github.com/trbarbour/cleap/blob/da857331d434ecaf7339426c17f42034102b6c7f/doc/reports/REPORT-CAF9B.md
