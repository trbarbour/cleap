# CA38 review and recommendations for CA39

[Codex assignments](TASK-AGDA-CA39.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA37.md)

[Main through #1761](https://github.com/trbarbour/cleap/tree/ab819a023895d5cc5451345a831ba019b23b910b) includes #1701, CA38A–T, CAF25, CAU1, I51 and the capped counter. **The next priority is the cost of refusing a request.** There is a direct way to compute the fewest guards needed. Prove it first and use it to bypass expensive failed searches without changing accepted routes.

## Decisions already implemented

- Tim chose [CA37G.Capped](../agda/clients/CA37G/Capped.agda) in #1761. Start with `capped as` for a visible-row upper bound and use the existing `turn` and `turns`. The default remains `unknown`. [CappedRight](../agda/clients/CA37G/CappedRight.agda) covers divided budgets. The option proposed and rejected in [CA38K][CA38K] was a different policy that selected regions from hints. Leave that policy private.
- [CAF25][CAF25]’s minute progress reporting landed in [I51](trace/I51.md) via #1742. #1757 subsequently moved the [workflow](../.github/workflows/ci.yml) to seventeen study jobs and four roots shares. Its own reported maxima were 1,233 and 1,098 seconds respectively. Measure both queueing and execution under overlap before adding more jobs. At the reported capacity of 40, two runs requesting 26 Agda jobs each cannot all start together. A quiet minute alone cannot diagnose a stalled worker.
- Tim’s fixed row display rule still applies. The new [first session](GETTING-STARTED-AGDA.md#a-short-first-session-and-the-way-back) in #1710 is a good point to try the system. [CAU1 §14][CAU1] reports a fresh guest trial of the short path and returns, with partial step 4 and no repeat of steps 6–10. Tim’s experience remains open.

## Minimum guards from the requested pairs

[CA38B][CA38B] gained 147 successes among 246 previously refused random requests. At x up to 30, “y is 1” still takes 591 ms to refuse. [The selector](../agda/clients/CA38B/Fast.agda) tries 108,345 pairs of unwanted points. Search strategy cannot recover that time.

Here is my proposed calculation for the two draws in [Fits](../agda/clients/CA35B/Language.agda). A guard deletes one pair. The task is to find a smallest set expressible by names that contains every wanted pair. Call the wanted set H, with 0 ≤ y ≤ x ≤ b. For nonempty H form

- X, the x values occurring in H.
- L, the largest depth x − y in H, **including** y = 0.
- D, the depths x − y in H with **positive** y only.

For each x in X let t = min(x,L). Keep depth t and every depth in D strictly below t. Depth k represents the pair (x,x − k). Discard all other x. The proposed minimum guard count is the number of retained pairs less |H|. If H is empty, one guard suffices and is necessary because an unguarded draw always leaves a result.

**Why it works.** By [the draw equations](../agda/clients/CA35B/Depths.agda), a yes before L would prevent the wanted point at depth L. Every depth in D must permit a stop whenever the draw actually asks that question. In every wanted branch all those stops below t are therefore forced. There must also be at least one result at or beyond t. These obligations are distinct. To attain the bound, name exactly X, leave the required earlier stops open, answer no at the other depths below L and yes at L when asked. A shorter draw ends at zero without asking. This includes every wanted pair and attains each branch’s lower bound. Counting y = 0 as a mandatory positive stop in D would wrongly force extra results on longer draws.

For “y is 1” with b = 30 the construction retains 494 pairs for 30 wanted ones. **464 guards are necessary.** Refuse the two-guard request as soon as a certified lower bound exceeds two. Other requests may admit several minimisers. For H = {(1,0),(1,1),(2,2)}, depth 1 can stop or continue in the longer branch. Either choice needs one guard, at (2,1) or (2,0). Equal cost does not select CA38B’s first route. Preserve the old selector on successes until the observer has been settled.

### Independent check

I enumerated the three answers (unanswered, yes, no) at every depth of both draws, collected the resulting pair masks, and assigned each such mask its population. All other costs began at infinity. For each bit, a mask without it took the lesser of its cost and that of the same mask with the bit. The result gives the minimum size of a nameable superset independently of the formula. I checked containment, nameability and this minimum for every mask.

| b | Conditions | Names alone | At most one guard | At most two | Largest minimum |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 8 | 7 | 8 | 8 | 1 |
| 2 | 64 | 35 | 56 | 64 | 2 |
| 3 | 1,024 | 155 | 408 | 720 | 5 |
| 4 | 32,768 | 651 | 2,660 | 7,048 | 9 |
| 5 | 2,097,152 | 2,667 | 15,704 | 58,100 | 14 |

All agreed, including both conditions at b = 0. This is a finite check and a proof argument. An Agda connection to the landed definitions, the cost of constructing H and any finite-fuel equivalence between different guarded plans remain to be established.

## Selection and interfaces

- [CA38A][CA38A] and [CA38Q][CA38Q] justify **target-only as the simple private baseline**. For the latter’s 180 requests I reproduced sums of seven-round medians of 20,719 ms for target-only, 19,420 for z ≥ 16 and 19,721 for the target-aware rule. The target-aware rule did best outside the large cases and had a 683 ms worst loss. Keep it selectable for medium requests. The first experiment found little overall advantage and both experiments used one bundle. Treat stopped ordinary runs as lower bounds. [Picked](../agda/clients/CA38Q/Picked.agda) proves strategy independence on the chosen route. It also permits reusing refusals for the same request and x bound across targets, z bounds and fuels.
- [CA38P][CA38P]’s three statements are a sound alternative to reflecting on thirteen private definitions. Keep the exact order laws for clients that observe the route. First investigate whether a reply-only client can use weaker premises. The hand search for equivalent guards was small and unrecorded. [CA38C][CA38C] proves equal outcomes at every fuel for equivalent named rows on the three-draw chain. Its proof does not cover guard execution. Prove or refute that extension before publishing new interface obligations.
- CA38C also closes the single-exclusion case with one new answer per draw at most. The example excluding z = 0 at bound one needs all three. Replace the cubic list of candidates with a constructive calculation from the shapes already proved.

## Counting and budgets

| Intended use | Recommendation and evidence |
| --- | --- |
| Exact distinct count | Use [CA38R][CA38R]’s direct route with the named cap. Direct won five of seven fresh classes in CA38K. The cap concerns distinct visible rows. Keep ordered search and repeated rows separate. |
| Useful interval at low credit | Test the ordinary client first privately. At credit 40, mean widths on 3,000 families were 12.31 direct, 3.93 capped direct, 1.58 client first and 1.07 capped client first. This population favours overlapping families. |
| Frequent regional reads | Carry [CA38L][CA38L]’s verdict. Read the single queue once at the end too. Prove the remaining multi-region implication before removing the global test. |

[CA38D][CA38D] closed family 311 at 32 without the 63 direct solves. It tested a different checkpoint from direct-at-once. On the first 100 held-out families at high credit I get 49.00 ms direct and 49.22 capped. Expect tighter unfinished bounds. [CA38G][CA38G] proves unique direct payments and the benefit of splitting credit. This compares subdivisions of the same budget. In CA38R’s four-block control, separate runs of eight and nine solves yield 5–7 and 4–6. Neither contains the other. Running eight then one with retained bounds is a different experiment. The capped handoff after ordinary work still lacks a general no-wider theorem.

**Reuse joint blocks selectively.** In CA38R’s capped two-phase run, 26,339 pairs and 16,347 triples recur among 68,077 direct solves. Eliminating all 42,686 would leave 109,600 total solves versus 121,266 capped direct. That is a best-case saving of 9.6% before indexing and storage. A count alone cannot supply a later intersection. [CA38H][CA38H]’s zero view is cheaper to try. Its reduction from 1,188 to 132 solves on twelve rings includes cross-region pairs that a regional caller already avoids. Measure the residual gain inside regions separately.

[CA38E][CA38E] proves the pivot argument, including partial streams and duplicate updates. [CA38F][CA38F] corrects the earlier inequality and proves the stronger exact result for **positive excess with exact block counts**. Preserve the weaker lower-bound statement for incomplete evidence. [CA38S][CA38S] found 374 exact answers before direct solves against 295 with first-hit evidence. The recorded 200-family medians are 712 ms for all evidence, 723 for first hit and 134 for direct alone. Keep evidence for callers that already have the ledger and care about avoiding further solves. Do not add it to the direct path.

## Saved sessions and resource limits

- [CA38I][CA38I], [CA38J][CA38J] and [CA38T][CA38T] now cover complete page prefixes and character cuts for a genuine single-owner transcript. Discard the incomplete tail before appending. Otherwise two fragments can form a valid line with a duplicated row. Before the first saved text, the query, first limit and layout are external premises. A later text does not detect every missing middle page. Three string laws, conversion to bytes and interruption during file replacement remain outside the end-to-end proof. Keep recovery private. One page per command reduces the unchecked suffix without changing the display.
- [CA38M][CA38M] bounds the gap to a **possible** later ending by three transitions. It gives no deadline for the actual search. Retain an observed status for planning.
- Prefer [CA38N][CA38N]’s new decoder for the next private version 3 experiment. At 1,024 accepted places, 945 ms became 852 and allocation fell from 1,482 to 1,122 MB. Measure symbol creation and reply production next.
- [CA38O][CA38O] correctly separates line length, significant digits, evaluation steps and arithmetic size. Leading zeroes still cost line space. Limit input while reading and test the boundary between the checked decimal model and the real parser. A character limit alone cannot bound memory already allocated upstream.

## Review scope

I checked landed reports, traces, inventories, selected declarations and drivers, batch heads and the current workflow. I ran the guard enumeration and recomputed selected medians from [CA38Q](../agda/ca38q/raw.csv), [CA38R](../agda/ca38r/raw.csv) and [CA38S](../agda/ca38s/raw.csv). I did not rerun Agda, the compiled benchmarks or the guest. No new shared adoption is requested.

[CA38A]: reports/REPORT-CA38A.md
[CA38B]: reports/REPORT-CA38B.md
[CA38C]: reports/REPORT-CA38C.md
[CA38D]: reports/REPORT-CA38D.md
[CA38E]: reports/REPORT-CA38E.md
[CA38F]: reports/REPORT-CA38F.md
[CA38G]: reports/REPORT-CA38G.md
[CA38H]: reports/REPORT-CA38H.md
[CA38I]: reports/REPORT-CA38I.md
[CA38J]: reports/REPORT-CA38J.md
[CA38K]: reports/REPORT-CA38K.md
[CA38L]: reports/REPORT-CA38L.md
[CA38M]: reports/REPORT-CA38M.md
[CA38N]: reports/REPORT-CA38N.md
[CA38O]: reports/REPORT-CA38O.md
[CA38P]: reports/REPORT-CA38P.md
[CA38Q]: reports/REPORT-CA38Q.md
[CA38R]: reports/REPORT-CA38R.md
[CA38S]: reports/REPORT-CA38S.md
[CA38T]: reports/REPORT-CA38T.md
[CAF25]: reports/REPORT-CAF25.md
[CAU1]: reports/REPORT-CAU1.md
