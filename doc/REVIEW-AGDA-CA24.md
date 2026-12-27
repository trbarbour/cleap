# Cubical Agda review after CA24

[CA25 and CAF12 briefs](TASK-AGDA-CA25.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA23.md)

## Recommendations for Tim

- **Approve CA24P's additive client with the same keys**, subject to integration checks below. Leave the old package and its proofs available. Offer the sum-key variant separately if desired. Changing the default verdict would be a further decision.
- **Offer credit-limited opening alongside the existing saved-search operation** after combining CA24O with CA24A's guard on moves. Keep the format unchanged. A caller sets its own limit.
- **Keep #871 and the current pin.** CAF11 is good evidence for the audit and for rehearsing a pin change. It leaves compiler and runtime compatibility to be tested separately.
- Keep the other proposals as studies. In particular, delay choosing an automatic product strategy until the first *returned answer* has been tested when earlier paths fail.

## What landed

Baseline [#926](https://github.com/trbarbour/cleap/tree/a5558f9c4fc1f028983c2952829f9404ea8a0f84). Both earlier review PRs #813 and #866 landed. [#892](https://github.com/trbarbour/cleap/pull/892) includes CA23Q and Saved. [#909](https://github.com/trbarbour/cleap/pull/909) includes CA24A/E. [#918](https://github.com/trbarbour/cleap/pull/918) includes CA23F/P, CA24B/C/G/I/L and CAF11. I compared those ten study reports from #909 and #918 with main. The remaining links pin provisional versions, including CA24R on its study branch. CA23L has no report visible here. Check local ownership before assigning it again.

I read the reports and traces, inspected selected Agda definitions, the proposed migration and audit rules, and recomputed timing summaries. The small exhaustive checks below are independent models. I did not run Agda, apply the migration or rerun the benchmarks.

## Packages and the cost of settling

[CA24M][CA24M] separates three costs. The report records which subtrees were skipped, a test can sometimes settle their status cheaply, and an unknown result may require visiting them. In its partly refuted example 1,191 visited nodes plus 10,630 on settlement account for all 11,821 ordinary nodes. This is measured on these examples. A cut or a cheap certificate changes that account. The estimates for the separate phases are differences between clients.

[CA24P][CA24P] resolves the main compatibility question. In [Right](https://github.com/trbarbour/cleap/blob/8ebafa77dd1a587c69222f37c396b485661d563c/agda/clients/CA24P/Right.agda), `ask-quick-same` and `ask-same` quantify over the package inputs and budgets. The [migration](https://github.com/trbarbour/cleap/blob/8ebafa77dd1a587c69222f37c396b485661d563c/agda/ca24p/migration.patch) adds `Client` and `ClientRight`, imports the implementation from CA24P and redirects the controls. It leaves existing imports of `Package` on the old code. Clients must opt in to see the speedup. Equality of returned values does not preserve every proof by unfolding. The in-place experiment failed in 17 of 45 modules. The additive experiment passed 47 modules and preserved the expected diagnostics of 21 refused files.

**Adoption conditions.** After the implementation lands, check the dependency closure of the new roots, the original and new imports side by side including a proof client, generator output, refused files and the full audit on the selected tree. Keep the stable entry point independent of subsequent study edits. If CA24P remains a dependency, document and maintain that dependency. Avoid a reverse import back into `Package`. Keep relocation separate.

| Partly refuted payment, fuel for the sum, median ms | CA19F | Same keys | Shorter, sum evidence |
| --- | ---: | ---: | ---: |
| Answers and quick verdict | 53.0 | 9.3 | 8.0 |
| Settled directly | 68.7 | 16.3 | 8.5 |
| Quick then settle if needed | 117.9 | 21.4 | 8.6 |

Ordinary search took 14.3 ms. Same-key settlement still loses here. At twice the size it wins, 173.3 versus 193.2 ms. With no skips and 200 unused keys joint demand took 3.3 versus the old 3.2 ms. The performance recommendation depends on demand and workload. I support carrying a report forward for settlement. Count report construction under actual compiled demand as well as proving that each projection is right.

**The shorter list requires a separate contract.** `no-contradiction` assumes both answers are known. It cannot rule out losing a known answer. For each evidence policy prove that an old known verdict remains known with the same status, or find a counterexample. Compare refutations and skipped regions at the same solver budget before comparing price evidence. A different order of spending the budget might change which subtrees are visited. The 8,640-query check is encouraging. Even a successful refinement proof permits unknown to become known. Keep the no-evidence form out of this claim. CA20F's `carried` shows why unused draws can be ignored only with the appropriate skipped-subtree argument.

## Replay, observations and evidence

[CA24O][CA24O] funds [the result of Saved's own parser](https://github.com/trbarbour/cleap/blob/53b65aa4704eefe88a005f90e42a1a8009ddd9ff/agda/clients/CA24O/Opening.agda). The allowance covers all replays in one opening. It does not cover ordinary pages, elapsed time, retained data or another opening. With sufficient credit for the event history the old responses and subsequent texts are preserved. With less, distinguish malformed or mismatched text, a suspended replay, spent credit and a proven overrun. A page already delivered before a later move stays delivered.

[CA24A][CA24A] supplies the missing guard. Decline a move from a ready session if credit is below its current count. Keep the session usable. For a combined client compare with the original on the event history with declined moves removed. A service admitting repeated openings needs a separate total allowance. [#919](https://github.com/trbarbour/cleap/pull/919) correctly records R4 as partial. Admission cannot establish who wrote the history. Preserve the distinction between malformed, out of range and valid but unintended.

[CA24B][CA24B] proves agreement after each allowance on both stores. Prefer the existing counted calls for small chunks. For a large single call an answer-free walk cut a reported peak from 6.3 to 0.04 MB. Neither eliminates a frontier of waiting choices. Measure the combined credit and memory policy before changing the shared client.

[CA24C][CA24C] removes a reachability premise from the observation test. For comparable answers a page at the **least** distinguishing budget suffices. A larger page can hide the difference in timing. For example a yield then silence and silence then the same yield can both finish in two transitions. A one-step probe separates them. Keep the initial status probe.

[CA24D][CA24D] makes the origin comparison precise. [Projection.path-once](https://github.com/trbarbour/cleap/blob/fc8d53f61eb86acf7977a24774bd9d93b12cf63a/agda/clients/CA24D/Projection.agda) recovers equality of origins from path equality within one certified program. Repeated administrative choices can lengthen the path without changing the derivation. Compare derivations across compilations. The page result covers both stores. Labelled notes on compressed paths remain a useful next proof.

## A first success may produce no answer

[CA23R][CA23R] is a good common interface for a dependent continuation. Each permission must justify preservation of the relevant decisions. Keep the source check first and make the optional dynamic check budgeted. Preserve the actual remaining fuel, decisions and cut state on every route.

The report's first-answer claim needs a narrower scope. [Serve.serving](https://github.com/trbarbour/cleap/blob/5cc93fa64d3863e0b933ad1f38940fee75f41b80/agda/clients/CA23R/Serve.agda) uses `but-first` on successes of the **left tree**. Consider two left successes 0 and 1, a right tree with one answer and a continuation that fails for 0 and returns a result for 1. Supply enough fuel. The first customer-visible answer comes from the second left success, where permission and a record may already be demanded. The same issue arises if the first right search fails. This is a control to run against the compiler. It does not challenge `joined-right`. To defer preparation until after a visible result, carry that fact through the continuation, including failure and cut.

[CA24N][CA24N] suggests a complementary route for complete demand. Prefer a scoped record where many successes agree early. A stored record needs sufficient fuel and agreement on right-tree decisions in a fixed tree and caller context. Reconstruct outgoing decisions with the current left path. Preserve the price information that makes reuse at smaller fuel sound. The reported 861 exact states versus 41 sufficient records for `captured 40` justify the experiment. At `triangle 60` all 61 still differ. The late-shared-key example favours a store. Compare streamed versions before transferring those conclusions to partial demand.

## Counting stopped blocks

[CA23F][CA23F] and [CA24R][CA24R] answer different questions. A feasible stopped block gives at least one winning row. Rejecting individual paid prefixes tightens the upper bound. For x and y with x required and only x paid, the reported intervals are [1,4] and [0,2]. Their intersection is sound. Use a single feasibility call as a cheap default. The reported threshold of six paid units depends on the examples and machine.

**A stronger lower bound is already available if prefixes are tested.** For a covered block let p be the number of paid open draws, d the number of independent open draw keys before paying, w the number of completions of the other requested keys per block row, and h the number of feasible paid prefixes. Count distinct consistent prefixes. Each feasible prefix has a witness, witnesses from different prefixes differ on a paid bit, and each has weight w. Thus the number of winning assignments is between

> h · w and h · 2^(d − p) · w.

The upper estimate ignores remaining guards. The lower estimate uses constructive witnesses from the existing calls. For x = y and one paid bit, both prefixes are feasible, raising the lower end to 2 from 1. Do not multiply a whole-block witness by the number of prefixes without testing them.

**Better still, count directly for this guard language.** [CA19B.Told](https://github.com/trbarbour/cleap/blob/a5558f9c4fc1f028983c2952829f9404ea8a0f84/agda/clients/CA19B/Told.agda) already adds the decisions and equalities for repeated keys. For a consistent conjunction of Boolean equalities and disequalities, each free connected component has two choices. With c free components on block positions the proposed count is 2^c · w, and inconsistency gives zero. Prove the correspondence with `solved` and [the account weight](https://github.com/trbarbour/cleap/blob/a5558f9c4fc1f028983c2952829f9404ea8a0f84/agda/clients/CA23F/Interval.agda). Count the positions constrained by the solver once. Count only the remaining external keys in w. Stopped splits still need bounds. Keep status separate.

I checked all distinct solution sets generated by closing the full cube under intersections with single-bit presets and pairwise equality or disequality on zero to five bits. Across 1,865 sets and 10,775 prefix lengths, the bounds held with w = 1. All nonempty fibres at a fixed prefix length within a set had equal size. The model has distinct keys and canonical prefix order. Transport to the actual repeated-key account remains proof work.

[CA24J][CA24J] gives a useful universal test by asking whether any guard can fail. Keep its coverage condition on the converse. Compare cost against the direct count, especially with many guards. [CA24K][CA24K] provides the projected analogue. Count only free classes seen in the selected coordinates. Separate impossibility from a consistent empty projection, which has one tuple. Saturation is sufficient even at a cut. The program may enforce more equalities.

[CA24S][CA24S] correctly groups clauses by common name including opposite polarities. Six clauses on one name need two cases instead of 64. Next branch on still-free classes when common names are identified or fixed. Preserve counts per answer tag. An ordered reader still needs its own proof.

## Orders, pages and status

- [CA24I][CA24I] is preferable when a caller may stop early. Keep a plain outcome for joint demand. The reply theorem is unconditional over schedules. The once-only pricing claim rests on compiled counts for a single evolving session. Branching from an older value may repeat work.
- [CA24L][CA24L] gives request order at arbitrary offsets. Without coverage the reader can silently supply false for an omitted key. Require coverage for the permutation claim. A request-order page preserves row identity through fuel changes, though its fates can change. Sorting a path page cannot recover that slice.
- [CA24Q][CA24Q] carries path pages in old order. Clean boundaries suffice to preserve the set. Its own `lucky` example shows this test can fail even when the set stays intact. For a clipped nonempty interval of length n, n distinct transported indices all within that same interval give an exact constructive test. Empty pages need no extrema. Keep the distinction between equal sets and equal order.
- [CA23P][CA23P] remains the right baseline for wide successful-row selection in path order. A success rank can shift as earlier rows win. Count successful completions under successive requested bits for a request-order selector. State which index is meant before comparing the clients.

## Arithmetic readers

[CA24E][CA24E] closes the three-test bound including tightness. [CA24F][CA24F] justifies jumping to a distant fee page. Keep the tail for sequential reads. Offset arithmetic still depends on operand size. [CA24G][CA24G] proves the generated change query takes a prefix when ones come first. Reversing the draws reverses the direction along the line.

For positive coefficients a and d in a·x + d·y = t, write g = gcd(a,d). Adjacent solutions in descending x change by (−d/g, a/g). The linear part of the draw price changes by (d−a)/g. The two positivity indicators together change by at most one in magnitude, since x decreases and y increases. Thus d > a gives nondecreasing prices and d < a gives nonincreasing prices. I checked 61,664 adjacent pairs including equal coefficients, with coefficients 1–6 and bounds 0–10, with no violation in either strict case. A formal proof should establish enumeration and handle empty lines as well.

For equal coefficients reduce to [CA24H][CA24H] when divisible. For a positive reduced target t at fuel b + c + 1 − t only pairs containing zero can be present. This gives a nonempty proper subset exactly when t ≥ 2, both bounds are positive and at least one reaches t. One endpoint then fits and replacing one unit by a unit of the other draw gives an interior witness. Conversely an interior witness needs both bounds positive and t ≥ 2. Treat target zero and impossibility separately. An endpoint API should state its own semantics at every fuel.

## Measurement checks and audit

I recomputed 914 medians of seven timed samples each across the eight linked files, excluding live-memory rows. For F and H I divided mutator plus collection time by repetitions. Elsewhere times include process start. These are within-study comparisons in milliseconds.

| Study and demand | Compared operations | Medians |
| --- | --- | ---: |
| [M][CA24Mdata], partly refuted CA19F | Quick then settle / shared report | 114.1 / 67.3 |
| [P][CA24Pdata], same-key client | Joint / settled / joint then settle | 9.3 / 16.3 / 21.4 |
| [I][CA24Idata], first of 60 productive blocks | Outcome / session | 11.9 / 3.4 |
| [L][CA24Ldata], final eight rows of 16 keys | Slice / lazy table / sort | 0.96 / 5.15 / 936.19 |
| [Q][CA24Qdata], batch of 64 rows, 64 keys | Finished / halted end | 36.73 / 1,200.89 |
| [R][CA24Rdata], five calls, two winners, 11 paid | Block / prefixes | 3.77 / 176.17 |
| [F][CA24Fdata], offset 999,990, length 10 | Jump / slice | 0.003 / 27.51 |
| [H][CA24Hdata], first at (60,60,60), fuel 120 | Direct / reference | 0.0017 / 59.81 |

[CAF11][CAF11] supports Tim's adopted token rule [#871](https://github.com/trbarbour/cleap/pull/871). Keep the exclusions for fixity declarations and pragma text and the bracket handling for nested `do`. Continue checking retained names. Agreement of 798 isolated interfaces with their joint run on 2.9.0 is a within-version test. One memory failure needed a serial retry. Preserve that diagnostic and cap concurrency by memory. The pin remains 2.8.0.2. Keep [#847](https://github.com/trbarbour/cleap/pull/847) with the integration owner. Measure queue time and contention before adding further CI work.

[CA23F]: https://github.com/trbarbour/cleap/blob/5e6c77525e8ea0db11cdb55bd7933ab79d66a8af/doc/reports/REPORT-CA23F.md
[CA23P]: https://github.com/trbarbour/cleap/blob/f546fd1defe63784a9bbea4619c0652aaba9e025/doc/reports/REPORT-CA23P.md
[CA23R]: https://github.com/trbarbour/cleap/blob/5cc93fa64d3863e0b933ad1f38940fee75f41b80/doc/reports/REPORT-CA23R.md
[CA24A]: https://github.com/trbarbour/cleap/blob/d277060d783a78b91bb08b0b1ed947015aba98d1/doc/reports/REPORT-CA24A.md
[CA24B]: https://github.com/trbarbour/cleap/blob/5f4b7050f6fa5259f8e95fa5e7b83480a4c8cdcb/doc/reports/REPORT-CA24B.md
[CA24C]: https://github.com/trbarbour/cleap/blob/7ab8973b2ee24d50f06cc58eb9380562e509e34f/doc/reports/REPORT-CA24C.md
[CA24D]: https://github.com/trbarbour/cleap/blob/fc8d53f61eb86acf7977a24774bd9d93b12cf63a/doc/reports/REPORT-CA24D.md
[CA24E]: https://github.com/trbarbour/cleap/blob/544359c122256d70450ee7a2d5471478dad69a9e/doc/reports/REPORT-CA24E.md
[CA24F]: https://github.com/trbarbour/cleap/blob/cee03a910d095cf126bc288c36ebe3b3d0395b93/doc/reports/REPORT-CA24F.md
[CA24G]: https://github.com/trbarbour/cleap/blob/47087109640fb6a603b84dbf479089ee1252e951/doc/reports/REPORT-CA24G.md
[CA24H]: https://github.com/trbarbour/cleap/blob/91e7593b0c6bd70ef3d5e4e14b30d5290f72f097/doc/reports/REPORT-CA24H.md
[CA24I]: https://github.com/trbarbour/cleap/blob/058cd9eb32e0a0331a93945396b0c7190d2c968e/doc/reports/REPORT-CA24I.md
[CA24J]: https://github.com/trbarbour/cleap/blob/0d61ac05ebd98d6e42a6d593adf27c9aa35217e1/doc/reports/REPORT-CA24J.md
[CA24K]: https://github.com/trbarbour/cleap/blob/486bd09219e0e3d2a290346f8cdfc8e995a745e7/doc/reports/REPORT-CA24K.md
[CA24L]: https://github.com/trbarbour/cleap/blob/ab7e40f529c745c7bb53543e02815c163a283438/doc/reports/REPORT-CA24L.md
[CA24M]: https://github.com/trbarbour/cleap/blob/96548332c17e54d52fa7b8269b997a5c1bc23977/doc/reports/REPORT-CA24M.md
[CA24N]: https://github.com/trbarbour/cleap/blob/85e303239be0db911166b4cbc6e82d96eb37f4b5/doc/reports/REPORT-CA24N.md
[CA24O]: https://github.com/trbarbour/cleap/blob/53b65aa4704eefe88a005f90e42a1a8009ddd9ff/doc/reports/REPORT-CA24O.md
[CA24P]: https://github.com/trbarbour/cleap/blob/8ebafa77dd1a587c69222f37c396b485661d563c/doc/reports/REPORT-CA24P.md
[CA24Q]: https://github.com/trbarbour/cleap/blob/e42aea49b272656cc58b25d44c7cf382bd524d4b/doc/reports/REPORT-CA24Q.md
[CA24R]: https://github.com/trbarbour/cleap/blob/e42d0a868dd880f644fe3a87812ad43ed4ee79fe/doc/reports/REPORT-CA24R.md
[CA24S]: https://github.com/trbarbour/cleap/blob/4aff2e6443f195e3117b85adca697c2d436dc3e9/doc/reports/REPORT-CA24S.md
[CAF11]: https://github.com/trbarbour/cleap/blob/bed5241f42c04b943dbd88e5003473a261b269c0/doc/reports/REPORT-CAF11.md
[CA24Mdata]: https://github.com/trbarbour/cleap/blob/96548332c17e54d52fa7b8269b997a5c1bc23977/agda/ca24m/raw.csv
[CA24Pdata]: https://github.com/trbarbour/cleap/blob/8ebafa77dd1a587c69222f37c396b485661d563c/agda/ca24p/raw.csv
[CA24Idata]: https://github.com/trbarbour/cleap/blob/058cd9eb32e0a0331a93945396b0c7190d2c968e/agda/ca24i/raw.csv
[CA24Ldata]: https://github.com/trbarbour/cleap/blob/ab7e40f529c745c7bb53543e02815c163a283438/agda/ca24l/raw.csv
[CA24Qdata]: https://github.com/trbarbour/cleap/blob/e42aea49b272656cc58b25d44c7cf382bd524d4b/agda/ca24q/raw.csv
[CA24Rdata]: https://github.com/trbarbour/cleap/blob/e42d0a868dd880f644fe3a87812ad43ed4ee79fe/agda/ca24r/raw.csv
[CA24Fdata]: https://github.com/trbarbour/cleap/blob/cee03a910d095cf126bc288c36ebe3b3d0395b93/agda/ca24f/raw.csv
[CA24Hdata]: https://github.com/trbarbour/cleap/blob/91e7593b0c6bd70ef3d5e4e14b30d5290f72f097/agda/ca24h/raw.csv
