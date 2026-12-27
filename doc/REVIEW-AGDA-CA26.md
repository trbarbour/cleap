# CA26 and CAF13 review

**Keep the approved CA19F client as the reference.** I recommend a named, opt-in client with the repaired key list, sum evidence and both indexes. The next implementation priority is the smaller set of equality conditions for repeated keys. For saved searches, offer reservations only where callers need the promise that a replay can finish. These are recommendations for Tim. This review changes no interface or policy.

[Dispatch CA27 and CAF14](TASK-AGDA-CA27.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Landed base #1005](https://github.com/trbarbour/cleap/tree/d4b040b4e08da41f331411834f5893cb8300a5ec)

## What is available

The base includes #958 and CA25L and M. Check batch contents, especially #980 and #1005, before allocating work. The linked reports below identify the exact revisions reviewed, including work visible on branches. I found CA26A–O, Q and S and CAF13. Keep CA26P, R and T with their existing owners and [landing requirements](TASK-AGDA-CA26.md#after-landing). CA26P still needs CA25C, CA26R needs CA25O and P, and CA26T needs CA25D and E. CA25C (#992) and CA25S (#1012) match the earlier review. No new CA23L report was visible.

I checked reports and traces against selected definitions and recomputed medians from the [D][CA26Ddata], [E][CA26Edata], [F][CA26Fdata], [G][CA26Gdata], [O][CA26Odata] and [S][CA26Sdata] samples. There are 217 groups of seven. Keep the denominators separate. E times batches of 100, O includes fresh process costs and S normalises mutator and GC time by repetitions. I did not rerun Agda or the benchmarks.

## Which solver can replace which?

[CA26A][CA26A] settles the cut example in the [previous review](REVIEW-AGDA-CA25.md). In `behind` the same three evidence keys occur in different orders. Permuting evidence leaves the verdict of a fixed report unchanged. Changing the first solver key changes where a contradiction is detected. Neither choice of evidence nor any index rescues the shorter solver here.

[CA26B][CA26B] closes the other direction. In `nested` at budget and fuel one, sum evidence recovers exhaustion despite the unused draw. In `fork` at budget two, five choices and fuel six, even sum evidence fails. It prices seven keys across mutually exclusive branches. No path needs more than six. Budget three also has a witness. Examples through seven in Python leave the general family open. A path meeting as many open keys as the price counts suffices to protect exhaustion. Failure of that condition alone predicts no loss.

[CA26O][CA26O] gives the stronger basis for an API decision. Use the first key of CA19F's **distinct list** ahead of the sum keys. CA19F retains last occurrences, so for x,y,x take y. Keep the gathering index or recovering this key can dominate the saving. For every offer, budget, fuel and index choice, all-draw evidence gives the original reply after erasing the extra explanation. Sum evidence preserves every known verdict and can improve unknowns (`Right.nothing-lost`). The reported 1,474 gains in 23,292 comparisons illustrate the theorem. They give no workload frequency estimate. Keep exact and improved modes distinguishable. Require a direct comparison against the installed #958 client, including retained space, before promotion. Leave the shorter solver experimental.

[CA26C][CA26C] counts addresses visited by quick inspection and settlement of **one** report. The sets are disjoint and together bounded by ordinary visits. Unknown followed by exhaustion costs all those visits. A cut or decisive price can save some. Solver and hint construction are outside this bound. Two independent calls can redo work. [CA25C][CA25C] provides a typed handle for CA23Q. Keep CA26P focused on #958 and check compiled sharing before promising savings for that client.

## Boolean blocks and changing pages

- [CA26E][CA26E] merits first use at the next CA19B revision. Link each later open occurrence to its first, and constrain each decided place once. Conditions plus open-key price equal positions. The same ordered rows survive. For 48 copies of one open key, 1,128 conditions become 47 and the batch median falls from 1,087.49 to 24.98 ms. Distinct keys still incur pair comparisons. Check clients that inspect intermediate stores or depend on definitional reduction before substitution. Row equality alone cannot justify those uses.
- [CA26D][CA26D] counts distinct projected tuples. A consistent block has 2^c visible tuples and 2^(c+h) full solutions for c visible and h hidden free classes. Account separately for any external multiplicity. Prove a uniform completion map before sampling by these counts. Summing across blocks needs disjoint **projections**. Two branches differing only in a hidden bit already defeat addition. [CA25S][CA25S] likewise cuts on free signed classes. Known literals and contradictory conditions must be resolved before pricing.
- [CA26F][CA26F] gives rank and inverse in request order. Use the first requested occurrence of a free class as its oriented digit, including external keys. Distinguish impossibility from zero free digits. For many blocks, count within each requested prefix. Concatenating individually sorted blocks can interleave ranks, and pre-deciding a prefix before running a fuelled tree can make an unaffordable path succeed.
- [CA26G][CA26G] emits newly won and lost rows once under coverage. Use the compact new ends before expanding rows. A longer halted route alone produces no such update. A consumer caching routes needs a separate change stream. Fuse continuation and change detection before sorting or rebuilding a table. Preserve the distinction between stable assignment positions (CA25H), path positions (CA25R) and success ranks.

## Promises to saved-search callers

[CA26H][CA26H] should be the model for ordinary page work. Run with the smaller of quota and remaining allowance and charge actual transitions. Reaching the requested count or end wins. If neither happens, equality of the two limits gives the caller's cut. Only a strictly smaller allowance gives `out-of-pages`. Return partial answers and the new position in either case. Reopening must have an explicit source of new funding.

[CA26Q][CA26Q] shows why a balance check at move time fails on a shared desk. Reserve the missing replay distance at admission and on moves. Maintain spent + reserved + free = initial credit, spend each slot's own reservation and release unused amounts when it ends. A corrupt overrun may be cheap to detect yet too expensive to admit. Keep unfunded distinct from invalid. Keep CA25T for the isolated case.

The guarantee is conditional on a permitted sufficiently large next replay call. Moves can reset progress and a command cap can exclude that call. Reserve a way to return the checkpoint before using the last command. A bound of m+1 lines for m commands, slot limits and input limits still leave page work and output volume to account for. Test all of these together before offering a service guarantee. Preserve the existing text format and partial R4.

## An optimal count-only probe bound

[CA26I][CA26I] is right to probe L first when fast rejection matters. For a counted page use one request and its actual cost. The following improvement concerns only a caller able to restart at the same snapshot and observe **just the number of answers**, with all probes limited to L transitions.

For 1 ≤ k ≤ L, the exact worst-case number of probes should be **ceil(log₂(L − k + 2))**. The candidates for the first transition yielding answer k are k through L and the sentinel L+1 for absence. Split this interval in half at m and ask whether the count by m reaches k. For k = 0 return zero immediately. For k > L report absence without probing.

For the lower bound, use [CA26J][CA26J]'s reachable patterns on either store. At a common stored number L+1, take L letters with answers in positions 1 through k−1, one more at the candidate if present, and silence elsewhere. At any quota the count has at most two possible values across this family, even if the caller also chooses the answer limit adaptively. A binary decision tree must separate all the candidates. This argument concerns reachable snapshots. It does not require realising every pattern at the beginning of a generated program.

I checked interval splitting on every binary pattern and positive k ≤ L through L = 12 (90,114 cases). CA27T should formalise both bounds. Insisting on one probe for every absence forces the first probe to distinguish L from L+1. The worst case becomes 1 + ceil(log₂(L − k + 1)), four instead of three when L = 7 and k = 1. Choose according to the contract.

Do not extend this to full page equality. When an answer and a silence exchange places after i transitions with a answers, quota i+1 distinguishes them for k > a. Even a larger quota can distinguish them **by status alone** if the tail is empty and k = a+1. Cost gives yet another observation. Preserve all three tests.

## Arithmetic and scoped reuse

[CA26K][CA26K] establishes minimal information for a valid prefix of generated change. Absolute fuel needs the delivered count. Additional fuel also needs the old limit capped at b+c. Neither validates untrusted history. Repeating a request against a snapshot may reproduce a reply that is unsafe to append twice.

[CA26L][CA26L] removes a source-language objection to two worths. Repeated addition suffices for 2x+3y=t. Keep the reverse-order check at the same fuel and the tie (3,1), (0,3) at t=9, bounds three and fuel four. [CA26S][CA26S] justifies preparing five numbers once and spending at most 44 arithmetic operations per count after preparation proportional to the second worth. This is an operation bound, with integer sizes still relevant. The compiled CA25L walk repeats the step search (3,002,000 tests versus 1,000 on worths 1,000 and 1,001). Hoist it in the private client first. In `found`, n is a last index. Keep n+1 solutions. Rising prices append, falling prices prepend, and level prices need separate endpoints and interior. A merge returning a list still needs a maintained split for the next update.

[CA26M][CA26M] bounds records for shared-first terms by upstream paths. It cannot promise reuse. Prefer ordinary search for shared-only and measure uncertain shapes. [CA26N][CA26N] safely discards an overflowing record before emitting from it. On loose40, 861 entries give 13 ms, one fewer gives 181 ms against 195 ms ordinary. A per-record limit leaves nested live totals and bytes open. Require a global bound and charge abandoned preparation before choosing defaults.

## CI and integration

[CAF13][CAF13] gives no memory-only reason to change the three-job split. The observed peak was 6.7 GB on 16 GB. Group maxima suggest 11.9 GB, while regrouping four heavy studies could put 15.4 GB in one job. Sampling and reclaimable file treatment matter. Retry only a demonstrated run-specific control-group OOM without a diagnostic, once in isolation. Cancellation, an unexplained kill or a genuine failure must remain visible.

Support [#1006](https://github.com/trbarbour/cleap/pull/1006) as a reversible response to the 30-minute limit and queue. All five study jobs passed in [run 52035417996](https://github.com/trbarbour/cleap/actions/runs/52035417996). The reported assignment covers 1,658 files once. Stressing its 12.4 GB estimate by 24% gives 15.38 GB. That leaves little margin and supplies no statistical bound. At 290 seconds of setup per job the two extra jobs would add about 580 runner seconds per run before other effects. Compare slowest job, total runner seconds, queue delay and actual peaks on repeated comparable runs before settling the split. Leave policy and workflow edits with their owners. Follow the landed single queue and take ready documentation between batches as [#979](https://github.com/trbarbour/cleap/pull/979) permits once integrated.

[CA25C]: https://github.com/trbarbour/cleap/blob/a32ea27b075cbe363959e2292f13e06f3e5a2e14/doc/reports/REPORT-CA25C.md
[CA25S]: https://github.com/trbarbour/cleap/blob/142326973b08a8405fc2b5b550f0610a7d6c9127/doc/reports/REPORT-CA25S.md
[CA26A]: https://github.com/trbarbour/cleap/blob/7c1bacf92be9d36e465373e64d080ab06961307d/doc/reports/REPORT-CA26A.md
[CA26B]: https://github.com/trbarbour/cleap/blob/ac01fce703698cc31d57453e198aaacb65e3e6c1/doc/reports/REPORT-CA26B.md
[CA26C]: https://github.com/trbarbour/cleap/blob/eb9b3cea5012e241b05aeb149a31e76940b4d63e/doc/reports/REPORT-CA26C.md
[CA26D]: https://github.com/trbarbour/cleap/blob/7364b36e8967a2a2e2b710d76d505df6d32f0e02/doc/reports/REPORT-CA26D.md
[CA26E]: https://github.com/trbarbour/cleap/blob/3967288732a337e609195af66171d15e9a5586ef/doc/reports/REPORT-CA26E.md
[CA26F]: https://github.com/trbarbour/cleap/blob/424d84d5933a5dfbef001fd460138ffced4a9e3a/doc/reports/REPORT-CA26F.md
[CA26G]: https://github.com/trbarbour/cleap/blob/4db52b87618b85b38280b73ed946a5e3bbe44838/doc/reports/REPORT-CA26G.md
[CA26H]: https://github.com/trbarbour/cleap/blob/33f1e1aae7488352727480267e68250dcd9165c8/doc/reports/REPORT-CA26H.md
[CA26I]: https://github.com/trbarbour/cleap/blob/f9b44ed94e09e79dfa085226866f29f22b2a8a53/doc/reports/REPORT-CA26I.md
[CA26J]: https://github.com/trbarbour/cleap/blob/d81b35ab0416642e765fe0789fd661c9448e4720/doc/reports/REPORT-CA26J.md
[CA26K]: https://github.com/trbarbour/cleap/blob/d8db5485659570f9c6d2f66294adcaadcc897d64/doc/reports/REPORT-CA26K.md
[CA26L]: https://github.com/trbarbour/cleap/blob/6ec554bd7f31eca6e3a70627213af4388bd545cf/doc/reports/REPORT-CA26L.md
[CA26M]: https://github.com/trbarbour/cleap/blob/d74c98f59ef10984eb9d69f43175cbe44ab3d293/doc/reports/REPORT-CA26M.md
[CA26N]: https://github.com/trbarbour/cleap/blob/cb2182e4efc4c8d23ab801ff501a6023ffc262a8/doc/reports/REPORT-CA26N.md
[CA26O]: https://github.com/trbarbour/cleap/blob/7e1d690408aff9424b9574356b8802e7f45e8784/doc/reports/REPORT-CA26O.md
[CA26Q]: https://github.com/trbarbour/cleap/blob/8e1131341156e509171a33e2c83759924374d95c/doc/reports/REPORT-CA26Q.md
[CA26S]: https://github.com/trbarbour/cleap/blob/0bdeab489b1ffb1048e832480bd23ef9e7b95f38/doc/reports/REPORT-CA26S.md
[CAF13]: https://github.com/trbarbour/cleap/blob/4da914d4557223efd28d18180878e317f8bc1fd9/doc/reports/REPORT-CAF13.md
[CA26Ddata]: https://github.com/trbarbour/cleap/blob/7364b36e8967a2a2e2b710d76d505df6d32f0e02/agda/ca26d/raw.csv
[CA26Edata]: https://github.com/trbarbour/cleap/blob/3967288732a337e609195af66171d15e9a5586ef/agda/ca26e/raw.csv
[CA26Fdata]: https://github.com/trbarbour/cleap/blob/424d84d5933a5dfbef001fd460138ffced4a9e3a/agda/ca26f/raw.csv
[CA26Gdata]: https://github.com/trbarbour/cleap/blob/4db52b87618b85b38280b73ed946a5e3bbe44838/agda/ca26g/raw.csv
[CA26Odata]: https://github.com/trbarbour/cleap/blob/7e1d690408aff9424b9574356b8802e7f45e8784/agda/ca26o/raw.csv
[CA26Sdata]: https://github.com/trbarbour/cleap/blob/0bdeab489b1ffb1048e832480bd23ef9e7b95f38/agda/ca26s/raw.csv
