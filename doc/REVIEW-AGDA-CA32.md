# CA32 review and recommendations for CA33

[Dispatch](TASK-AGDA-CA33.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA31.md)

[Main through #1375](https://github.com/trbarbour/cleap/tree/5a3df3da925f27308e7ec899c02aec2e32423e3e) contains #1315, CA32A–T, CAF19 and the CA31K repair (#1313). No CA32 prerequisite remains open. Keep the installed defaults. The best next deliveries are a source-to-answer proof for the guide, exact counts for sparse intersections and a compact way to exchange several selected rows.

## What the reader can rely on

**Adopt [CA32A][CA32A]’s explanation of fuel in the tutorial.** For the guide’s connector equation x + 4y = t with bounds b and c, [Exact](../agda/clients/CA32A/Exact.agda) proves that the certified call exhausts precisely from fuel b + c onwards. Its ordered answers are the nested loops with a per-pair test. A draw v from 0 through m costs m when v = 0 and m − v + 1 otherwise. Add the two costs. This is search fuel, independent of the solver budget.

For t = 4, b = 4, c = 2, fuel 3 through 5 gives (4,0) and cut. Fuel 6 also gives (0,1) and exhausts. A cut can still contain every solution. For t = 12 with those bounds, (4,2) is the only solution and costs two. Distinguish completeness of these answers from exhaustion of this search.

The theorem permits prior decisions leaving both draws open. Decisions on the draws require a residual model. The remaining translation question is how the source declaration relates to the executable call. Keep [CAU1][CAU1] assigned to the [guide](GETTING-STARTED-AGDA.md). No newer trial from Tim is recorded. Test the optional Certified example on a revision containing the client and keep the original pin usable.

[CA32B][CA32B] justifies fixed offers for common charges 0–2 and the ordinary route otherwise, even under presets. The gain depends on problem size. Repeating a small request does not amortise anything. Keep this as an example. Before adding a general product to the generator, test a private package for an already known natural coefficient.

## Solver and resource decisions

- [CA32C][CA32C] preserves the first witness and unused probes. The 903-choice probe fell from 145.8 to 13.4 ms with the index. Prefer [CA32Q][CA32Q] for future experiments. Meter choices and key bits and settle from the report when interrupted. The two-hidden case took 10.29 ms with 200,000 credits versus 134 settling immediately. The credit was tuned on these cases. On computed numbers ordinary search took 21.7 versus 152.6 ms. Keep probing private. The [bound](../agda/clients/CA32Q/Bound.agda) excludes building support, the guard and solver work.
- [CA32N][CA32N] fixes a real accounting omission. The node charge covers work to prepare keys, and a promise defers it to an explicit settlement. Use this design for repeated complete reads. A first-pair-only caller can skip the shelf entirely. Charge pending promises and provide cancellation. Use proved arithmetic comparisons for new external limits. The billion-unit example warrants an audit of existing callers before any shared replacements.
- [CA32J][CA32J] amortises validation while allowing cancellation between pieces. Keep validation even for an empty wrong-code request. Choose piece length for the desired stopping points. All demands still arrive as one list. [CA32O][CA32O] supports variable positive grants by total rows at fixed fuel. Zero stops the reader and a refused page leaves the checked prefix intact. Reaching the last available row does not imply that the underlying search exhausted.

## Counting distinct projections

Use [CA32E][CA32E]’s conflicting visible positions first. Weighted intervals are useful on wide inputs, with strict separation required. [CA32D][CA32D] proves the previous review’s discount and the advantage of selecting profitable predecessors over taking all at a fixed ledger and plan. Optimal selection remains open. [CA32R][CA32R] is the preferred private client with a finite allowance when the upper limit matters. For the 20-by-20 grid it reached 2,160 in 400 solves and about 63 ms versus 2,502 in 780 solves and 113 ms.

The [comparison theorem](../agda/clients/CA32R/Right.agda) holds with matched zeros and solves. Changing the initial zeros can change the plan. Additional triples cost solves without improving either endpoint in 110 of 8,197 families. Retain CA31R with certified zeros for expensive solves. [CA32F][CA32F] supports the simpler no-sweep policy with a look every n−1 solves for n > 1. Keep the near sweep for demonstrated high-cost containment cases.

[CA32G][CA32G] turns the weighted bounds into a practical calculation for one shared product of visible-position weights. For ten equal images of 256 tuples, products took 11.3 ms versus 140.8 listing the union. Hidden free classes give no extra factor. Keep CA31G’s compatibility check for block-specific weights. Try sums of several products for correlated weights.

### Close the gap on the cube

The [plane benchmark](../agda/ca32r/run.py) finishes at 4,006–4,078 even though the upper endpoint is exact. A client can certify the number from the same intersections. If every four distinct blocks contain a pair proved disjoint, no tuple occurs four times. For each tuple of multiplicity 1, 2 or 3, singles minus pairs plus triples counts it once. Hence **union + pairs = singles + triples**. A partition into three groups with disjoint members within each group suffices. The test is sufficient. Some families without such a partition also have multiplicity at most three.

For the 16³ cube, 14, 13 and 13 parallel planes in the three directions give 40 × 256 singles, 533 × 16 pair contributions and 2,366 triple contributions. That yields 10,240 − 8,528 + 2,366 = **4,078**, independently 4,096 − 2 × 3 × 3. The 533 pairs and 2,366 triples match the 2,899 solves reported. Verify coverage of the actual ledger before claiming no extra solves. A partially paid ledger must retain sound intervals.

### When is the fourth question necessary?

Use [CA32P][CA32P] for four blocks when exactness matters. Ten pair/triple solves plus one separately funded four-way solve suffice. Keep direct enumeration for small visible domains. Avoid exponential expansion to arbitrary families.

There is a sharper stopping test. Given all proper nonempty intersection counts, let q be the unknown four-way count. For each nonempty proper index set I, let b(I) be the alternating sum of counts for proper supersets **including I**, starting positive at I. By inclusion–exclusion the number of tuples belonging to exactly I is

- b(I) − q for singles and triples,
- b(I) + q for pairs.

Consequently q lies between max(0, all −b(pair)) and min(all b(single), all b(triple)). Use signed arithmetic or rearrange the inequalities before natural subtraction. A singleton interval determines the union without another solve. For unrestricted finite sets every integer inside is attainable by allocating those many distinct tuples to each exact membership pattern and q to all four. A fixed ambient size or a restricted block language may rule out some constructions. Retain the parity pair as a genuine ambiguity control.

I checked all 32,768 ways to give each of the 15 nonempty patterns zero or one tuple. The interval always contained the actual q. It collapsed in 32,385 cases, including 17,025 with no empty triple. The additional savings over CA32P’s other early exits still need measurement.

## Continuing and sharing searches

| Evidence | Recommendation |
| --- | --- |
| [CA32H][CA32H] | For long mixed lists try two levels at actual branching points and chunks of 16. The structural bound is 2^d − 1 retained forks, excluding payload and output. Old branches persist. Test workloads that move to a new region. |
| [CA32I][CA32I], [CA32T][CA32T] | Keep typed state in process. Across processes, the private bit-list plan language supports a checked reachable place. Restoring includes the selected row first. A rank need not be its search ordinal. A different valid place can pass, so the text cannot attest to past consumption. Compare a shared plan header against repeated whole texts before proposing a format. |
| [CA32K][CA32K], [CA32L][CA32L], [CA32S][CA32S] | Use the map and reference table for large pools under one owner. Keep lists for small pools. A group clear helps when all holders participate. Retain individual clears for independent callers since a skipped wish can leave capacity stranded after a sibling exits. Test a family-local update next. |
| [CA32M][CA32M] | On decline, obtain the final frame and move to a funded desk. A replay of T consumes T. A declining desk then needs free room in its replay budget up to the last page’s starting number. For one page that totals 2T. This is compatible with a single reservation on the original desk. A desk retaining the old search can proceed with T at a memory cost. |

## Integration and evidence

[CAF19][CAF19] observed 42 seven-job runs, longest 1,408 seconds. [§3.27](integration/merge-log.md) later recorded 1,700 of 1,800 seconds. #1350 already installed eight jobs. Measure them before further changes. [#1371](https://github.com/trbarbour/cleap/pull/1371) supersedes the log’s temporary stop on shared landings. Follow [rule 5](CHECKS.md) and retain separate wall-time reporting for user-visible delays.

I reviewed the reports and traces, checked selected Agda sources and regrouped recorded samples for B–M and P–T into 1,096 seven-round groups, separating B by call count and excluding M warm-ups. I checked the four-set formula independently. Proof runs and compiled measurements are Claude’s. I did not rebuild Agda or rerun the benchmarks.

[CA32A]: reports/REPORT-CA32A.md
[CA32B]: reports/REPORT-CA32B.md
[CA32C]: reports/REPORT-CA32C.md
[CA32D]: reports/REPORT-CA32D.md
[CA32E]: reports/REPORT-CA32E.md
[CA32F]: reports/REPORT-CA32F.md
[CA32G]: reports/REPORT-CA32G.md
[CA32H]: reports/REPORT-CA32H.md
[CA32I]: reports/REPORT-CA32I.md
[CA32J]: reports/REPORT-CA32J.md
[CA32K]: reports/REPORT-CA32K.md
[CA32L]: reports/REPORT-CA32L.md
[CA32M]: reports/REPORT-CA32M.md
[CA32N]: reports/REPORT-CA32N.md
[CA32O]: reports/REPORT-CA32O.md
[CA32P]: reports/REPORT-CA32P.md
[CA32Q]: reports/REPORT-CA32Q.md
[CA32R]: reports/REPORT-CA32R.md
[CA32S]: reports/REPORT-CA32S.md
[CA32T]: reports/REPORT-CA32T.md
[CAF19]: reports/REPORT-CAF19.md
[CAU1]: reports/REPORT-CAU1.md
