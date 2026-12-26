# Cubical Agda review of CA23, saved searches and CAF10

[Next briefs](TASK-AGDA-CA24.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Earlier review and assignment PR](https://github.com/trbarbour/cleap/pull/813)

## Decisions for Tim

1. **CA23Q.** I recommend the combined implementation as the candidate for the next CA19F revision. Keep a joint answer and verdict operation. Limit a separate fast verdict to all-draw evidence. Before switching the package, require a comparison through the actual public interface, including the cost of settling an unknown result.
2. **CAF10.** Adopt P2 as a pin-change check. Qualify P1 on a disposable copy before adding it to the gate. The known gap in recognising `with … in` needs a regression case and a stated treatment. Keep #807 active throughout.
3. **Saved searches.** Keep the format Tim adopted in [#862](https://github.com/trbarbour/cleap/pull/862). Narrow the claims about damaged text and distinguish admission from validation. Offer cumulative replay credit at the client boundary. Leave trusted `resume-at` alone.

No change to the production host, strict depth-first reference, trusted base or solver defaults follows from this review.

## Evidence and ownership

The executable baseline is [#863](https://github.com/trbarbour/cleap/tree/01be3ec847ba15075c2f918e327ed5881e20bc81). [Batch #861](https://github.com/trbarbour/cleap/pull/861) includes CA11J change 11, CA23B/C/D/G/M/N and CAF10. I compared those seven study reports with main. The audit split [#785](https://github.com/trbarbour/cleap/pull/785) and retained-name rule [#807](https://github.com/trbarbour/cleap/pull/807) landed. At inspection the other reports linked below were outside this baseline, including F and P on study branches. Links pin the versions reviewed. Verify the final files before consuming them. Keep CA23L and R with their owners. SAVED includes the CA23O controls.

I reviewed reports and traces, sampled Agda definitions and theorem statements, checked a finite arithmetic model and recomputed timings from recorded data. I did not rerun Agda, GHC or the audit. The independent starts use only the landed baseline. The earlier review PR is a source of briefs, never a build prerequisite.

## Saved searches and what survives a restart

[SAVED][SAVED] implements the [design](https://github.com/trbarbour/cleap/blob/c2c5a57ab61671a1689904156f71f4afe778ddaa/doc/DESIGN-SAVED-SEARCH.md) with an important improvement. The program print includes the query encoder. Swapping two input positions can change what a saved query means even if the tree builder stays fixed. Keep the explicit first-limit choice. A caller promising a fixed order should require `exactly`.

Three distinctions matter before describing this to clients.

- [HeaderRight.only-own](https://github.com/trbarbour/cleap/blob/c2c5a57ab61671a1689904156f71f4afe778ddaa/agda/clients/Saved/HeaderRight.agda) establishes that an admitted text is the canonical save for this owner **at the decoded first limit and count**. It says nothing about which count the writer reached. [OpeningRight.goes-on](https://github.com/trbarbour/cleap/blob/c2c5a57ab61671a1689904156f71f4afe778ddaa/agda/clients/Saved/OpeningRight.agda) starts from a real run, its own text and a sufficient length limit. An in-range replacement can pass and resume elsewhere. An overrun can pass the header but never yield a page.
- R4 asks for detection of missing and added characters too. In the reported trials, 3 of 2,657 deletions and 46 of 29,887 insertions were taken for another place. The single substitution and unequal adjacent exchange results are useful, narrower guarantees. Record R4 as partial and qualify R5 accordingly. If complete insertion and deletion detection is required, bring a versioned proposal back to Tim. The finite print and reflection implementation also make R2 and R3 conditional. A reciprocal range size alone gives no measured probability of agreement between revisions.
- [Opening.handle](https://github.com/trbarbour/cleap/blob/c2c5a57ab61671a1689904156f71f4afe778ddaa/agda/clients/Saved/Opening.agda) delegates to [CA22M.step](https://github.com/trbarbour/cleap/blob/01be3ec847ba15075c2f918e327ed5881e20bc81/agda/clients/CA22M/Client.agda). A move while checking restarts even on the same store. A per-call allowance cannot bound the sum. [CA23D][CA23D] confirms the 9 versus 25 example and proves conservation of replay credit, including abandoned work. Carry one allowance across the validation attempt. Report insufficient credit separately from an invalid number. A ready client should decline a move it cannot fund. Charge ordinary page work separately.

[CA23A][CA23A] gives a good client policy. Keep the live session during active reading. Replaying before pages 2 through 2,000 of a one-transition schedule costs 1,999,000 extra transitions. If successive positive replay positions at least double, the total is bounded by twice the last. Use that as a guard on discretionary discards. A forced pause may override it. Keep cached status associated with the same position.

[CA23B][CA23B] is valuable where retained answers dominate. On the list store, a pause with 65,535 answers fell from 6.3 to 0.05 MB. With 14 MB of waiting choices the peak barely moved. Try short counted chunks first and compare the answer-free checker on both stores. A transition allowance is no wall-clock deadline.

[CA23C][CA23C] gives a precise comparison for adaptive readers. Observe initial exhaustion, then silent or yielding steps and subsequent exhaustion. The zero-cost look distinguishes an ended search at budget zero. Agreement through q suffices even when requests depend on previous replies. Extend the list-store result to both stores before using it to justify a representation change. Equal returned values can still have different certified origins.

## Fee arithmetic and symmetry

[CA22P][CA22P] connects the generated fee client to its source and its all-fuel formula. Keep the independent status rule and demand-driven pages. The uncertified guard illustrates the risk of choosing a solver by default. Retain ordinary search as fallback. Racing two solvers would need a separate cost and cancellation study.

[CA23M][CA23M] is the preferred specialised implementation for this query. Keep the generated query as the specification. The all-fuel ordered equality is stronger than membership at full fuel. A page at a large offset can still walk a long prefix.

### At most two downward adjustments

Here is a paper argument for the observation in [Direct](https://github.com/trbarbour/cleap/blob/01be3ec847ba15075c2f918e327ed5881e20bc81/agda/clients/CA23M/Direct.agda). For positive target t put r = t − 1. At every candidate x + 2y = r. Substitution in `paid-for` gives

> b + c + y + [x > 0] + [y > 0] ≤ m + r.

The starting y is at most the truncated difference (m + r) ∸ (b + c). If y is 0 or 1 the recursion can descend at most once. Otherwise the difference is exact and b + c + y ≤ m + r. After two decrements, even two positive indicators fit. This proves at most **three tests** including the initial test. The later x ≤ b check can still return an empty list. For t = 121, b = 120, c = 60 and m = 100, y starts at 40 and first passes at 38.

I compared the recurrence with descending y and exhaustive bounded x, filtering by the fee equation and the original draw prices. All 314,721 ordered lists agreed for t and m from 0 through 32 and b and c from 0 through 16. This checks the model, including truncated subtraction. The Agda cost proof remains open.

Generalise carefully. For x + a·y = r with positive a, lowering y by one changes the linear part of the price by 1 − a. The x indicator can add one. Thus a ≥ 2 suffices for a nonincreasing price. For a = 1, b = c = 2, r = 2 the prices in descending y are 3, 4, 3. At fuel 3 the affordable rows have a hole. The no-fee two-unit case is a good next client.

[CA23N][CA23N] explains why the first answer needs a named draw order. For the symmetric sum, exchanging the draws reverses the list after swapping coordinates. At an odd target with equal bounds there is no fixed answer to select when a solution exists. With unequal bounds even forgetting the order inside the first pair can fail. Offer the relation, a stated traversal, or a choice carrying an explicit preference.

## Tables, solutions and projections

**Correction to my CA22 review.** I treated the 1,024 rows in the CA22E account as work the compiled solver necessarily performed. [CA23G][CA23G] shows that GHC produced one valuation for a one-answer demand, with ten valuation steps. Retain the existing solver for a single block. The cursor earns its place through continuation and deferred pricing of later blocks. Asking for final status up front still requires all prices.

| Question | Recommendation and limit |
| --- | --- |
| Where does an assignment move? | [CA23E][CA23E] transports a covered row within its old end's interval and back. A finished row keeps its absolute position. Earlier unresolved rows can win later and increase its success rank. Store identity independently of rank. The node count excludes bit work. |
| Which order can be promised? | [CA23J][CA23J] gives a two-split obstruction for the full table. Check coverage separately and choose at the largest fuel to be used. Failure excludes literal path order. A caller can still enumerate in request order and look up each fate, avoiding a materialised sort. [CA22F][CA22F] can accept successful rows even when the full table fails. |
| How should a page be read? | Prefer [CA23H][CA23H] for covered full tables. Halving at each paid split depends on coverage. For successful rows [CA23P][CA23P] carries powers and an index, dropping a power only for an open requested key. Keep the request word for bit order. Reuse preprocessing only for the same inputs. Uncovered duplicates still have one first rank. |
| How many assignments will win? | [CA23F][CA23F] gives a nested, weighted interval. A feasible stopped block contributes at least one solution's weight. Its upper bound can still be the entire block. A single feasibility query can cost as much as finding the first solution. Compare against residual checks and full counting. Retain cut even for a singleton interval. |
| How do shared private bits count? | [CA23I][CA23I] correctly solves all outstanding private conditions together. With x and z false, (x or y) and (z or ¬y) has zero completions despite two separate counts of one. Use this for short lists. Case splitting can grow exponentially and proves length only. |
| When is projection complete? | [CA23S][CA23S] proves saturation against the caller's attainable universe. Repetitions, presets and equalities shrink it. The program can shrink it further, so failure to saturate leaves the question open at a cut. Keep witnesses by tuple value. Seek a way to compute the bound without listing the universe. |

## Sharing and the cost of a verdict

Use [CA22N][CA22N] first, at the actual environment and remaining fuel. A failed source test leaves independence undecided. [CA23K][CA23K] provides a sound fallback with separate node and comparison budgets. Preserve ordinary search when either expires. Fuel bounds depth but can admit exponentially many nodes. Conversely a test budget can be wasted beyond reachable fuel. Keep their combination with CA23R's owner. Treat 30 ms as an estimate for the sampled workloads. A first-page caller can rationally choose zero inspection.

[CA23Q][CA23Q] preserves the reason for an unknown verdict as well as the settled outcome. On the wide sum example, one late test with both indexes meets the earlier 9 ms estimate. With enough all-draw evidence the separate verdict can avoid search. With no skips it can gather 200 unused keys needlessly. Asking separately and then requesting answers can repeat the search. Keep the joint call as the ordinary operation. Settlement was checked for equality but remains unmeasured.

### Independent timing checks

I recomputed medians for 462 groups of seven timed rows across the six files below, excluding separate live-memory rows. For fee data I added mutator and collection seconds and divided by repetitions. Other rows use elapsed batch time including startup. Entries are medians in ms. Compare within a row only.

| Recorded input | Compared operations | Medians |
| --- | --- | ---: |
| [CA23G][CA23Gdata], first of 60 productive blocks | Original / reader | 11.3 / 3.2 |
| Same file, first behind 60 refuted blocks | Original / reader | 12.9 / 12.8 |
| [CA23H][CA23Hdata], 256 keys, one middle row | Page / repeated selection | 60.04 / 4,983.15 |
| [CA23P][CA23Pdata], 256 keys, 16 drawn, last success | Indexed / original | 8.726 / 444.015 |
| [CA23Q][CA23Qdata], wide sum, joint demand | CA20F / one test only / indexes only / both | 44.7 / 15.3 / 31.5 / 9.2 |
| Same file, no skips, all draws | Combined joint / separate verdict | 3.3 / 4.6 |
| [CA22P][CA22Pdata], target 121, zero rows with status, fuel 180 | Certified client / reference | 0.0019 / 283.63 |
| [CA23M][CA23Mdata], same target and fuel, all rows with status | Arithmetic / pruned / plain / reference | 0.0059 / 261.05 / 286.00 / 288.54 |

## Audit and integration

[CAF10][CAF10] found identical interfaces for 694 isolated module checks against the joint run at its baseline. The fixtures explain why this cannot be assumed. A private, unused declaration can borrow a builtin from an unrelated earlier import and disappear from the retained definitions. #807 then has no name to check. This concerns import evidence. Agda still checked the declaration.

P1 is worth pursuing as a complementary check of recorded tokens. Test nested syntax, overloaded literals and dropped definitions with positive neighbours. In particular exercise the reported `do` and `let` ambiguity. Specify what to do with unclassified syntax before making it a refusal. The 19-second prototype reading is distinct from the incremental cost inside the gate. P2 should compare isolated checks and interfaces on a pin change, including new builtin syntax. Random order in CI cannot establish independence.

I support the coordinator's reversible third study job in [#847](https://github.com/trbarbour/cleap/pull/847). Keep the audit split and verdict unchanged. Check exactly-once assignment on the integration tree and track the slowest job, queue time and aggregate runner time separately. A smaller study job may leave a different job on the critical path.

[SAVED]: https://github.com/trbarbour/cleap/blob/c2c5a57ab61671a1689904156f71f4afe778ddaa/doc/reports/REPORT-SAVED.md
[CA23Q]: https://github.com/trbarbour/cleap/blob/bb626c85a64d6ad8177648bfcf08b8d91c2a1055/doc/reports/REPORT-CA23Q.md
[CA23S]: https://github.com/trbarbour/cleap/blob/5ae61be6e4b31ecee0ea0494dceebae7355408e3/doc/reports/REPORT-CA23S.md
[CA23K]: https://github.com/trbarbour/cleap/blob/bf5254d55c896355fe2adfab0d159d39d3166773/doc/reports/REPORT-CA23K.md
[CA23J]: https://github.com/trbarbour/cleap/blob/8f94513f8cdfd83707890332c71d7c7336a7ddba/doc/reports/REPORT-CA23J.md
[CA23A]: https://github.com/trbarbour/cleap/blob/93604ead91d6318391dbd29f25cd84742764f84e/doc/reports/REPORT-CA23A.md
[CA23I]: https://github.com/trbarbour/cleap/blob/fcb2d6ca0284fcac196db85570d3269de778d467/doc/reports/REPORT-CA23I.md
[CA22P]: https://github.com/trbarbour/cleap/blob/858ae420c06f0f3d81e287c7f78787b87ee5167d/doc/reports/REPORT-CA22P.md
[CA23E]: https://github.com/trbarbour/cleap/blob/2bbae252cdf57b928fae2e6674a123152cfa00bc/doc/reports/REPORT-CA23E.md
[CA22N]: https://github.com/trbarbour/cleap/blob/aece111deaf79881df1caf6143509b4d02945f6b/doc/reports/REPORT-CA22N.md
[CA23H]: https://github.com/trbarbour/cleap/blob/d6693ca49e59c087c40de3194730187e39a423d3/doc/reports/REPORT-CA23H.md
[CA22F]: https://github.com/trbarbour/cleap/blob/8f76041a99270ee77753cc30cb45d2901d703c8a/doc/reports/REPORT-CA22F.md
[CA23B]: https://github.com/trbarbour/cleap/blob/15b18208034c93c280be7b2155f976d99975f21d/doc/reports/REPORT-CA23B.md
[CA23N]: https://github.com/trbarbour/cleap/blob/906bc3ba8391944d0b8131ce34314885ba39b2c7/doc/reports/REPORT-CA23N.md
[CAF10]: https://github.com/trbarbour/cleap/blob/830710b74cf86bf8cc5b7a5d234fe271868c1bdd/doc/reports/REPORT-CAF10.md
[CA23C]: https://github.com/trbarbour/cleap/blob/0aeea15b360548460638b05d1aee86b73724d9fe/doc/reports/REPORT-CA23C.md
[CA23M]: https://github.com/trbarbour/cleap/blob/aedef2e1639dc801add861db85ad581e51ef7102/doc/reports/REPORT-CA23M.md
[CA23D]: https://github.com/trbarbour/cleap/blob/2125a4bae09e426ab132512ce677a5f092b648cd/doc/reports/REPORT-CA23D.md
[CA23G]: https://github.com/trbarbour/cleap/blob/2f8f3e40daa4eda5d555263d5047ecc56d49c08f/doc/reports/REPORT-CA23G.md
[CA23P]: https://github.com/trbarbour/cleap/blob/f546fd1defe63784a9bbea4619c0652aaba9e025/doc/reports/REPORT-CA23P.md
[CA23F]: https://github.com/trbarbour/cleap/blob/49f21dbc21daa9f2efd9f1a1ca292c836fa9589a/doc/reports/REPORT-CA23F.md
[CA23Qdata]: https://github.com/trbarbour/cleap/blob/bb626c85a64d6ad8177648bfcf08b8d91c2a1055/agda/ca23q/raw.csv
[CA23Gdata]: https://github.com/trbarbour/cleap/blob/2f8f3e40daa4eda5d555263d5047ecc56d49c08f/agda/ca23g/raw.csv
[CA23Pdata]: https://github.com/trbarbour/cleap/blob/f546fd1defe63784a9bbea4619c0652aaba9e025/agda/ca23p/raw.csv
[CA23Hdata]: https://github.com/trbarbour/cleap/blob/d6693ca49e59c087c40de3194730187e39a423d3/agda/ca23h/raw.csv
[CA23Mdata]: https://github.com/trbarbour/cleap/blob/aedef2e1639dc801add861db85ad581e51ef7102/agda/ca23m/raw.csv
[CA22Pdata]: https://github.com/trbarbour/cleap/blob/858ae420c06f0f3d81e287c7f78787b87ee5167d/agda/ca22p/raw.csv
