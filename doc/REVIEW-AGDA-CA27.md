# CA27 and CAF14 review

**Keep one solver budget per request.** A second budget cannot improve on the smaller one's quick information for the same key list. For an exact status use settlement, or discharge the unknown case directly when the generated query carries the evidence described below. The strongest immediate engineering opportunity is to reuse CA19A's existing compiler for repeated names.

[Next studies](TASK-AGDA-CA28.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Reviewed main at #1021](https://github.com/trbarbour/cleap/tree/6e98e1c3dd945540de99df884d82dddcf21c889b)

## What changed since #1016

#1016 landed. Batch #1021 brought in CA25D/E/O/P/Q and CA26F/G/H. This clears the named study dependencies of [CA26R and T](TASK-AGDA-CA26.md#after-landing). Keep those assignments with their owners. CA26P still awaits CA25C (#992) at this base. Check local work for CA23L and CA27D/E/N. I found eleven CA27 reports and CAF14. Links below pin the exact heads including branch work. A report on a branch supplies no dependency for immediate work.

Tim chose the single-search opening with credit according to [#1026](https://github.com/trbarbour/cleap/pull/1026). Leave its integration to its owner. None of the following recommendations adopts a new interface.

## Solver verdicts

[CA27A][CA27A] proves the boundary previously observed on examples. At fuel one, empty supply and positive length l and budget k, for `late 1 l 2` compare l+2 with 2k. Below it both are unknown, above it both know cut, at equality only CA19F knows cut. Both settle to no answers and cut. At k=1 the critical length would be zero, outside the theorem. Use CA25A's separate `late-twice` witness. Read “no fixed budget” as **no positive fixed budget**. Budget zero prunes nothing. Retain the first-key repair recommendation in the [CA26 review](REVIEW-AGDA-CA26.md), subject to CA27O.

[CA27C][CA27C] explains the apparent reversal. On a fixed list with fixed evidence and fuel, a larger budget finds at least the contradictions the smaller one finds. This can hide the first visible cut. Root affordability does not improve with budget. The smaller budget knows every verdict the larger knows and the larger visits no more nodes. Neither constraint inspections nor elapsed time follows just from that. Across different lists those comparisons do not apply.

Decline the general combiner. Trying the smaller first wastes the second call on exactly the cases it cannot help. Trying the larger first can save visits, at the risk of two searches. In the only-smaller-tells load I get 14.8 ms for small, 8.0 for large with status unresolved, 18.7 for large then small and 14.0 for large settled. Six loads cannot select a universal budget.

[CA27B][CA27B] offers a better way to avoid the second search. For independent numeral-bounded upTo draws with the translated terminal test, continuing through each draw exposes all sum keys. Ordinary exhaustion therefore pays the evidence price. With sum evidence and the certified route, **unknown implies cut**. Give this consequence to a typed client of that fragment. All-draw evidence needs coverage of all draws by the sum for this argument. The long path belongs to ordinary execution even when pruning skips it.

Qualify the report's “after any earlier decisions” in the theorem table. `Right.sum-paid` also takes an agreeing assignment and `Through δ e P`. A preset value can hide later open keys. `Controls.stopped` ends at fuel one with price two. The whole-query theorem starts with empty decisions. Never reinterpret unknown globally, especially on dependent bounds.

## Conditions, counts and sessions

**Amend the previous implementation advice.** [CA26E's addendum][CA26E] identifies [CA19A.Compile.added](https://github.com/trbarbour/cleap/blob/6e98e1c3dd945540de99df884d82dddcf21c889b/agda/clients/CA19A/Compile.agda). It constrains the first occurrence of a decided key and links the rest. CA26E constrains every decided occurrence directly. Both avoid all pairs. Use the existing `added-test` as the bridge to consistency and compare through CA19B's actual ordered consumer. No reason yet to install a second condition generator. Keep CA27D's lookup experiment distinct.

[CA27F][CA27F] justifies a joint solve on renamed-apart hidden names with corresponding selected positions equated. Count each image, subtract their common image once and retain a constructive list witness. This counts distinct tuples. Multiplicities need separate information. Reconcile interface order before joining. Joint-first is useful for a disjointness certificate. If a side is known empty, skip the joint solve. For many blocks investigate prefix partition or shared intersections before paying for every nonempty subset. The checker timeout for duplicated calls in `twice^` warrants testing a single recursive call followed by doubling separately in normalisation and compiled code.

[CA27G][CA27G] makes a strong case for keeping a session for repeated wide selections. For 256 keys with different orders and 32 distant ranks I get 25.33 versus 1,071.12 ms. Even one selection benefits from marks and an initial count. Isolate their contribution before recommending the whole index for one lookup. Keep CA23P for matched orders where appropriate. Equality to fresh selection holds for all histories. The table interpretation requires coverage. Reopen on changed fuel. The index keeps all initial successful paths and can grow on misses. Check the top count before descending and bound retained places before offering long-lived sessions.

[CA27H][CA27H] bounds pricing by the number of lines in a fork tree. With 61 blocks, 100 cold status requests charge 6,100 prices. Sharing the returned warm session reduces that to 61 when exhaustion warmed everything. A cut may leave work. Even full warming leaves 610 solves for ten full readers. Share actual rows for identical demands when affordable. Warm only when predicted repeated pricing pays for preparation. Check compiled evaluation separately from the equality of replies.

## Saved searches and delivery

[Saved.Funded](https://github.com/trbarbour/cleap/blob/552a2d0a8f70dcf9a2d9d7c4a008e123b931aa22/agda/clients/Saved/Funded.agda) in #1026 re-exports the existing implementation. That is a good fit for Tim's choice. The [compatibility lemmas](https://github.com/trbarbour/cleap/blob/552a2d0a8f70dcf9a2d9d7c4a008e123b931aa22/agda/clients/Saved/FundedRight.agda) concern opening the stored text with the matching owner, mode and input bound. Opening starts validation. It does not certify the number or provide enough credit to reach it. Preserve declined move, depleted credit and invalid number as separate outcomes. Reopening can provide fresh credit. Neither new work nor a shared desk is covered.

[CA27I][CA27I] correctly reserves the checkpoint after each prospective reply. Its length can decrease when the check number changes. If a page cannot be sent, roll it back. Keep work and move charges when only a notice is sent. The opening refusal sits outside the bound. Before readiness the caller must retain the original text. Room limits transmitted symbols. A withheld page still consumes work and can retain both states. At 50,000 transitions the report sees 114 MB against about 3 MB for pages of 1,000. Use the smaller size for trials. Charge attempted work even on rollback and account for framing and refusal before promising a channel limit.

[CA27K][CA27K] supports trimming overlapping honest replies for append-only change. Check query, starting count and absolute limit. If another reply advances the count during a retry, strict acceptance can reject the retry. Trimming tolerates that race once the promised reply arrives. A correct label can accompany a wrong row. Keep `Honest` explicit. [CA27L][CA27L] rules out transferring simple trimming to equal worths. At target three and bounds four, fuel six gives both endpoints, seven inserts between them and eight changes status alone. Use a base slice and an insertion position. Distinguish reachable slices, which may number fewer than three, from validation of arbitrary supplied rows.

[CA27M][CA27M] supplies the right global entry invariant including partially built records. Prefer it over independent caps. With nested 40 the largest record has 328 entries but the simultaneous total is 6,880. At 328 the run took 28 ms, against 21 for search at each success and 13 with full room. Keep the last-success shortcut. A limit cannot predict reuse, bound work on empty records or price decisions, continuations and retained answers in bytes. Charge abandoned construction independently.

## Closing the counted-probe gap

[CA27J][CA27J] settles plain fresh probes for horizon q ≥ 2. The page at two determines the page at one because a fresh search cannot finish at exactly two. Quotas 2 through q suffice and the worst case requires q−1 per side. The lower bound uses a sufficiently large first limit. With costs there is a gap of one. Here is a proposed strengthening for **adaptive callers correct on all fresh inputs**, without an advance promise of the answer count.

For n ≥ 1 take q = 2n+1 and two identical fresh words. Each begins with a gap followed by n copies of (answer v, gap). On either side independently consider n+1 possible single changes.

1. Swap the answer and gap in pair j, for 1 ≤ j ≤ n.
2. Replace the final gap by one more answer v.

After the opening gap the words fit the two pending subtrees of CA27J's construction. Every change affects the notes by q. A probe for k answers within w transitions detects swap j only if w = 2j with k ≥ j, or w > 2j with k = j. In the first case it stops between the letters and in the second the cost of answer j changes. Detecting the extra answer requires w ≥ q and k > n. These tests are mutually exclusive across the n+1 alternatives for a **single** probe.

Follow the transcript on the equal pair. Fewer than 2(n+1) probes leave a side and a change unseen. Making that change preserves every observed reply, hence every subsequent adaptive choice, yet changes the correct comparison. This would match CA25K's n+1 upper bound on the equal input. The extra-answer alternative is illegal if the caller is promised exactly n answers per side. Keep that problem separate.

I checked the one-probe separation property for n=1 through 60 and all k,w from zero to q+1, **317,740** combinations, comparing answer counts for identical v, cost and completion. This is a finite model. CA28S should check realisability, statuses and the adaptive argument in Agda.

## CI and evidence

Support [#1006](https://github.com/trbarbour/cleap/pull/1006) for time headroom. [CAF14][CAF14] models a slowest job falling from 1,176 to 838 seconds while aggregate study time rises from 3,299 to 3,959. That trades 660 runner seconds for 338 seconds on the longest study job before queueing. The [recorded comparison](https://github.com/trbarbour/cleap/blob/77c0270099ca780de4d3b7fc681c0b2d2fa5f091/agda/caf14/recorded/compare.txt) covers 1,644 grouped files at #1005. The full routing check includes 1,714. Keep revision and denominator with each count. Memory is missing for 29 of 175 groups. Group peaks treated as simultaneous can overestimate overlap and omitted groups can underestimate it. Neither split has a demonstrated memory guarantee. Compare actual queue and runner times after landing. Keep workflow changes with their owner.

I compared the reports and traces with selected Agda declarations and checked the sample groupings in [C][Cdata], [G][Gdata], [I][Idata], [K][Kdata], [L][Ldata] and [M][Mdata] (229 groups of seven after warm-up). C and G use process times. K's 3.305 versus 5.838 ms for clean delivery versus retry uses mutator plus collection time per repetition. M separately adjusts startup. I did not rerun the Agda checks or compiled benchmarks.

[CA26E]: https://github.com/trbarbour/cleap/blob/684839b7d6ce7b9e539dd972e32b7581b286bc58/doc/reports/REPORT-CA26E.md
[CA27A]: https://github.com/trbarbour/cleap/blob/24f1be5a272be2eafb6eb48e13a84c304c514dca/doc/reports/REPORT-CA27A.md
[CA27B]: https://github.com/trbarbour/cleap/blob/54907bc004d48c62ecc7472d8e804256e2b7991a/doc/reports/REPORT-CA27B.md
[CA27C]: https://github.com/trbarbour/cleap/blob/5bbfee7e40a2254377bdd44560563e076aef4fb3/doc/reports/REPORT-CA27C.md
[CA27F]: https://github.com/trbarbour/cleap/blob/9a88262cd91ec6eacf3ad6c9d713f0badd8e8f59/doc/reports/REPORT-CA27F.md
[CA27G]: https://github.com/trbarbour/cleap/blob/c2571280d33a8a8e0ef7507d1daec4f29c5d213b/doc/reports/REPORT-CA27G.md
[CA27H]: https://github.com/trbarbour/cleap/blob/a625dcac48e2c545f6e7694913c1f88b08e9e694/doc/reports/REPORT-CA27H.md
[CA27I]: https://github.com/trbarbour/cleap/blob/6c93b0f08b4662e02d5c08888b46d3ab3b33091e/doc/reports/REPORT-CA27I.md
[CA27J]: https://github.com/trbarbour/cleap/blob/6946802421af5924d194de8a138453f2af29cacf/doc/reports/REPORT-CA27J.md
[CA27K]: https://github.com/trbarbour/cleap/blob/25e4a324432e6e390948c6f82033712ffe90bce7/doc/reports/REPORT-CA27K.md
[CA27L]: https://github.com/trbarbour/cleap/blob/285e8392adeba8a07de27be5651411b69eb090ad/doc/reports/REPORT-CA27L.md
[CA27M]: https://github.com/trbarbour/cleap/blob/bf180cd37fda539e8389c710debc93d60bf6a4c2/doc/reports/REPORT-CA27M.md
[CAF14]: https://github.com/trbarbour/cleap/blob/77c0270099ca780de4d3b7fc681c0b2d2fa5f091/doc/reports/REPORT-CAF14.md
[Cdata]: https://github.com/trbarbour/cleap/blob/5bbfee7e40a2254377bdd44560563e076aef4fb3/agda/ca27c/raw.csv
[Gdata]: https://github.com/trbarbour/cleap/blob/c2571280d33a8a8e0ef7507d1daec4f29c5d213b/agda/ca27g/raw.csv
[Idata]: https://github.com/trbarbour/cleap/blob/6c93b0f08b4662e02d5c08888b46d3ab3b33091e/agda/ca27i/recorded/raw.csv
[Kdata]: https://github.com/trbarbour/cleap/blob/25e4a324432e6e390948c6f82033712ffe90bce7/agda/ca27k/raw.csv
[Ldata]: https://github.com/trbarbour/cleap/blob/285e8392adeba8a07de27be5651411b69eb090ad/agda/ca27l/raw.csv
[Mdata]: https://github.com/trbarbour/cleap/blob/bf180cd37fda539e8389c710debc93d60bf6a4c2/agda/ca27m/recorded/samples.csv
