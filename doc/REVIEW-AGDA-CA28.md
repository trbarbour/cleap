# CA28 review and recommendations

[CA29 and CAF16 assignments](TASK-AGDA-CA29.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Main at #1143](https://github.com/trbarbour/cleap/tree/b19ded70933e805712f383c5b68402905aaaf960)

**Tim can now try the [guide](GETTING-STARTED-AGDA.md) through writing a second program and restarting a search.** Claude ran the instructions from a cold Nix store. The most useful next step for a programmer is to remove the proof boilerplate exposed by that exercise. For the runtime, fix the duplicated computation in CA15B first.

## Decisions for Tim

| Proposal | Recommendation | What would change |
| --- | --- | --- |
| [CA28G][CA28G] | **Approve a separate small change** to CA15B.Count | Use one recursive result in `twice^`. Keep the name, type and computation equation. Run the full gate on the shared edit. |
| [CA28O][CA28O] in [#1144](https://github.com/trbarbour/cleap/pull/1144) | **Support a named certified entry point** after landing and comparison to the installed clients | Require a route certificate and expose the exact outcome. Leave ordinary and improved clients intact. Keep runtime path testing experimental. |
| [CAU1][CAU1] | **Prototype the three-argument proof rule privately first** | Test a single rule with two genuinely different clients before choosing a public module. Keep the usability thread on the reader's next exercise. |

These are recommendations. Tim already authorised the CA19B simplification in #1087 and the separate improved CA19F client in #1136. Both landed. No further adoption, pin or workflow change is made here.

## What landed and what was checked

#1037, #1042 and #1044 landed. At the review base all CA26 and CA27 follow-ups reviewed here are on main. Of CA28, B, C and O were still on [#1145](https://github.com/trbarbour/cleap/pull/1145), [#1146](https://github.com/trbarbour/cleap/pull/1146) and #1144. The links in this review pin those reports to the inspected heads. The others link to landed reports. B and C cite Lean PR #1033 in their reports and traces. Their briefs are in [#1037](https://github.com/trbarbour/cleap/pull/1037). Have the owners correct those references. No CA23L report was visible on main. Check local ownership before allocating anything under that name.

I compared the reports and study traces with selected Agda declarations, including the installed clients. I regrouped 570 timing series of seven readings each across the twelve [sample files](#timing-samples), excluding separate live-data rows. I also checked the proposed union bounds below by enumeration. I did not rerun Agda, GHC or the benchmark workloads.

## Search and solver choices

[CA27O][CA27O] now has a public consequence. [CA19F.Improved](../agda/clients/CA19F/Improved.agda) preserves the answers and every known status of the default client, can resolve more unknowns and agrees on settlement. The imported [theorems](../agda/clients/CA19F/ImprovedRight.agda) matter because quick replies can differ. Keep the same-key default. Retain both indexes for the improved route. [CA26P][CA26P] earns its keep when a caller asks several questions of one search. Preserve the original quick reply after settlement even if it said unknown. One construction is a compiled observation. A retained handle can also keep the frontier alive. Recheck retention before offering it for Improved.

[CA28B][CA28B] gives a stopping rule for investigating lost information. Once a check can consume the longest announcement, the report stabilises. The height bound is cheaper to obtain. CA27C justifies halving within one fixed solver policy. Never compare budgets while silently changing the key list. When loss was immediate I get 50.2 ms for scanning versus 251.1 for halving. With no loss the same comparison gives 142.6 versus 12.3 ms. Try budget one before exponential bracketing when early losses are common. Keep this diagnostic out of the ordinary query path.

[CA28C][CA28C] identifies the hidden open keys of **one** draw exactly. Selecting the first value of upTo 200 can leave price 199 for zero remaining work. Another draw can still read a hidden key. Do not subtract that price from an enclosing query without a scope proof.

[CA28O][CA28O] proves `Right.ask-right` from `Through-route`. If exhaustion would pay the sum's evidence price, unknown can only mean cut. Independent numeral-bounded draws supply the certificate. For earlier decisions use the residual query and its certificate, as in `chain-after-right`. On a failed runtime path test retain unknown or settle. In particular the dependent bundle benchmark measures a refused path. It does not provide a certified result.

In the compiled long case `change 300 120 60`, fuel 120 and budget eight, I get 6.19 ms certified and 486.03 ms settled. The large saving comes from avoiding 160,371 ordinary visits. Impossibility of payment is compatible with **cut**. When the initial search already sees a cut or proves exhaustion, the avoided work can be zero. The study uses CA23Q's sum list. Compare against both installed APIs, account for copying after decisions, and report refusals separately. The observed behaviour of repeated keys in `weighed` is grounds to attempt a less restrictive certificate. It cannot justify a general conversion.

## Counting, projection and selection

**Fix the recursion at its source.** [CA15B.Count](../agda/clients/CA15B/Count.agda) makes two identical recursive calls. At exponent 16 the recorded counts are 131,071 calls versus 17. [CA28G][CA28G] reuses CA27F for the experiment. In CA15B keep a private local helper `double n = n + n` and use `double (twice^ k)` in the successor clause. This unfolds to the old equation without importing a later study into the foundation. At 24 free names the compiled count takes 3.75 versus 226.19 ms including startup. The old 64-name run timed out. The private edit checked 29 direct users and the CA23S refusal. Check the full import closure and generated code as well. Linear additions still operate on growing integers.

[CA28A][CA28A] gives the right boundary for the landed CA19A reuse. Compare ordered rows, prices, status and reading behaviour. Internal stores may differ. [CA27D][CA27D] already compares its trie against this newer CA19B. It helps many distinct keys, with costs depending on name length and unary positions. Keep it private until long common prefixes and a full plan workload are measured.

[CA26T][CA26T] gives a common completion count for feasible prefixes of one Boolean block. [CA27E][CA27E] supplies inverse maps between full rows and a visible tuple plus hidden free bits. Both exploit a store whose forms use at most one name. Uniform hidden bits sample rows of a fibre uniformly. Unequal row weights or overlapping projections across blocks require more information.

[CA27P][CA27P] is the preferred rank and inverse for a covered plan when the row and block suffice. At 16 keys and four blocks of 14 draws the sampled one-row comparison is 1.00 versus 403.04 ms. Check outside blocks for overlap on requested rows. Do not infer disjointness after projecting away keys. Keep CA25F when the route matters. For a single general selection [CA28H][CA28H] favours indexed counting plus marks. The crossed 256-key example falls from 314.94 to 43.28 ms with indexing and to 20.14 with both.

For repeated requests use [CA28Q][CA28Q]'s range check and per-session cap. A warm request saves work only on branches sharing useful places. A cap can fill with the wrong prefix. Charge the initial paths and retained forks separately. For consecutive rows of one block [CA28E][CA28E]'s cursor simplifies continuation, while direct rank remains useful for jumps. Few digit flips need not make rendering cheaper.

[CA28D][CA28D] combines new results and the next stopped paths. Replace the latter even when there is no new result. Use the simpler continuation when no changes are read. [CA28F][CA28F] buys progressively tighter count bounds with a separate split allowance. Start leftmost for balanced plans, allow other policies for skew. Exact bounds leave the original cut intact. A split unit does not bound the cost of solving the blocks it reveals.

## A cheaper bound for many projected blocks

[CA28P][CA28P] confirms that three pairwise overlaps can coexist with an empty triple. Use its exact seven counts for three aligned projections, skipping the triple when any pair is empty. For larger families try the following before enumerating subsets.

Let U be the number of distinct visible tuples, S the sum of individual image sizes, P the sum of pairwise intersection sizes, and F the total intersection weight on **any forest** of block indices. Then

> **U + F ≤ S ≤ U + P.**

A tuple present in r ≥ 1 images contributes r to S. Its containing vertices induce at most r−1 forest edges and exactly r(r−1)/2 pairs. Summing proves both inequalities constructively. A maximum-weight forest gives the tightest upper bound of this form. The upper bound is exact when each tuple's vertices induce a connected subtree. The lower bound is exact when no tuple occurs more than twice. With a triangle-free overlap graph both triple and higher intersections vanish, so singles and pairs suffice.

I enumerated all 65,536 ordered families of four subsets of a four-element universe, including empty and duplicate images. A maximum-weight forest gave equality in 58,840 families. The pair lower bound was exact in 14,641. Both were strict in 5,712. These are model checks, not workload frequencies. CA29D should mechanise the inequalities and equality cases. For partial pair information, a known forest still works, but omitting an unmeasured pair from P can invalidate the lower bound.

## Saved searches and delivery

[CA27Q][CA27Q] shows why a desk should settle outstanding replays from reserved credit at the command cap. Return each text or an invalid-number result. The final operation can consume the remaining reservation and command admission alone gives no per-user page progress. [CA28I][CA28I] and [CA28R][CA28R] settle the rollback rule. Restore the pre-page position, charge every attempted transition, and include refusal frames and checkpoint text in room accounting. If no frame fits there may be silence. A notice can also obscure the reason. Provide a recovery contract before making a shared service. Start with pages around 1,000 transitions for trials. The reported 3 MB versus 114 MB at 50,000 illustrates the cost of retaining the old state. Keep Saved.Funded unchanged.

[CA28K][CA28K] verifies individual ranks for change. `check-reply` verifies the **entire remaining suffix**, including absence at the next rank and the right status. A deliberately short page needs a different contract. Compare the intended query and fuel outside that check. [CA28T][CA28T] needs slice-aware insertion for equal worths. The two-try progress result assumes the requested replies arrive. Reordering honest messages differs from changing their contents. Use `vouched` when needed and compare its cost with just computing the patch locally. Investigate the slow comparison in CA27L's recogniser.

[CA27S][CA27S] connects prepared 2x+3y to the generated search in both draw orders under repeated grants. Preserve the split for the next update. [CA28L][CA28L] gives the least initial fuel for k answers in at most 32 arithmetic operations after preparation. Zero answers need zero fuel. An unattainable positive count has no such fuel. The general result concerns the two draws. Generated bridges cover change, equal worths and both orders of 2 and 3. A tie can deliver several rows at once. The kth delivery, exhaustion and the remaining replay cost are different quantities.

## Cost of reuse and observation

[CA26R][CA26R] finds no reason to pay for a separate independence inspection inside the scoped product. [CA27N][CA27N] allows reuse with agreement on the keys read and enough original fuel. Restore the current history in each result. Canonicalise decisions by name. A linear scan for a matching record can still dominate. [CA27R][CA27R] supports a source forecast for full enumeration with ordinary execution on uncertain inputs. Use ordinary execution for first-answer demand unless a stronger guarantee applies.

[CA28M][CA28M] charges both key collection and construction, including abandoned and empty records. A work limit complements CA27M's live-entry cap. It cannot price comparisons or predict useful reuse. Keep it opt-in. [CA28N][CA28N] requires upstream work through pair k+1, at most k rejected pairs at cost w each, and cost a to the successful answer. The bound is search(k) + k·w + a in visits. Retain patience two as a study baseline. It provides no latency guarantee. Distinguish waiting for a visible answer from switching after a fixed number of successes.

[CA27T][CA27T] proves the earlier count-only bounds. At horizon seven and k=1, balanced probes need three in the worst case and immediate rejection of absence costs four. Prefer continuing a live session or using one counted request where available. [CA28J][CA28J] moves the earliest isolated plain-page difference to three when **both** first limits are zero. Mixed limits undo the improvement.

[CA28S][CA28S] closes the counted comparison gap and strengthens the [previous review](REVIEW-AGDA-CA27.md#closing-the-counted-probe-gap). For n ≥ 1 even a promise of exactly n answers still permits a final silent step beyond the horizon. The last probe can distinguish termination at q from termination at q+1. Keep n+1 in the worst case. The proved n-probe contract also requires both searches to continue past q. This sufficient condition leaves other contracts open, for example an externally supplied completion time. The hard family uses large first limits.

## Usability and CI

[CAU1][CAU1] recorded 40 seconds to fetch and enter the shell and 45 more to the first answer on one cold x86-64 Ubuntu host. The original tutorial, a separate connector-cost program and saved-search restart all worked. Claude's scripted trial cannot answer how clear the guide is to Tim. Keep one usability owner. Prioritise Tim's first obstacle, otherwise extend the reader's own program with saving and replay. Keep the separate proof-rule study away from the guide.

[CAF15][CAF15] supports keeping #1006's five jobs and current assignment. The offline five-job model moves the slowest job from 749 to 689 seconds by ordering alone and to 662 with balancing too. Machine variation, missing measurements and queueing make those savings uncertain. Collect end-to-end evidence before maintaining a new timing table. Preserve the existing gates and retry policy.

## Timing samples

The comparisons above use within-study units and demand. Samples checked include [28G](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca28g/compiled.csv), [28O](https://github.com/trbarbour/cleap/blob/cdb7892c47a9d623f4a8ce03122193d5e6bd79ee/agda/ca28o/recorded/raw.csv), [28B](https://github.com/trbarbour/cleap/blob/06ce6d1e1ef8aa2b9fbbd11459b3d599ee5d4c31/agda/ca28b/raw.csv), [28C](https://github.com/trbarbour/cleap/blob/0479501baf56e6195e01536f3200b0d22e6392c6/agda/ca28c/raw.csv), [28H](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca28h/raw.csv), [27P](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca27p/raw.csv), [28Q](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca28q/raw.csv), [28P](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca28p/raw.csv), [26P](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca26p/raw.csv), [28F](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca28f/raw.csv), [28E](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca28e/raw.csv), [28D](https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/agda/ca28d/raw.csv).

[CA26P]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA26P.md
[CA26R]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA26R.md
[CA26T]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA26T.md
[CA27D]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27D.md
[CA27E]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27E.md
[CA27N]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27N.md
[CA27O]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27O.md
[CA27P]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27P.md
[CA27Q]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27Q.md
[CA27R]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27R.md
[CA27S]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27S.md
[CA27T]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA27T.md
[CA28A]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28A.md
[CA28B]: https://github.com/trbarbour/cleap/blob/06ce6d1e1ef8aa2b9fbbd11459b3d599ee5d4c31/doc/reports/REPORT-CA28B.md
[CA28C]: https://github.com/trbarbour/cleap/blob/0479501baf56e6195e01536f3200b0d22e6392c6/doc/reports/REPORT-CA28C.md
[CA28D]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28D.md
[CA28E]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28E.md
[CA28F]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28F.md
[CA28G]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28G.md
[CA28H]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28H.md
[CA28I]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28I.md
[CA28J]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28J.md
[CA28K]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28K.md
[CA28L]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28L.md
[CA28M]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28M.md
[CA28N]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28N.md
[CA28O]: https://github.com/trbarbour/cleap/blob/cdb7892c47a9d623f4a8ce03122193d5e6bd79ee/doc/reports/REPORT-CA28O.md
[CA28P]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28P.md
[CA28Q]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28Q.md
[CA28R]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28R.md
[CA28S]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28S.md
[CA28T]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CA28T.md
[CAF15]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CAF15.md
[CAU1]: https://github.com/trbarbour/cleap/blob/b19ded70933e805712f383c5b68402905aaaf960/doc/reports/REPORT-CAU1.md
