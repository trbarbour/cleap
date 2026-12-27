# CA29 review and decisions for CA30

[Dispatch](TASK-AGDA-CA30.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA28.md)

Reviewed against [main through #1199](https://github.com/trbarbour/cleap/tree/087b1f369ed54d39dcb70968ec6951830119a4de). CA28O/B/C (#1144–1146), CA29A–T and CAF16 have landed, some through groups. The most useful next delivery is a small certified client with a working example. Keep a separate thread on first use.

## Tim’s decisions

**CA28G is done.** Tim approved the [counting change](reports/REPORT-CA28G.md). [#1149](https://github.com/trbarbour/cleap/pull/1149) landed through #1173. [Count](../agda/clients/CA15B/Count.agda) now doubles by addition in the successor case of `twice^`. No second patch.

**CA28O has met the comparison condition.** Proceed with the named, opt-in [certified chain client](reports/REPORT-CA28O.md) under [CA30A](TASK-AGDA-CA30.md#ca30a). Keep Client as default and Improved available. The certificate makes eligibility checkable at the call site and gives a predictable single search. Keep the underlying general route proof available to specialists.

- [CA29Q][CA29Q] [Compare](../agda/clients/CA29Q/Compare.agda) proves `as-client` and `as-improved` for every budget and fuel given `Drawn-all` and `Chain-offer`. Equality includes order, multiplicity and final status. The route cannot be refused even after decisions.
- Neither installed client takes prior decisions directly. [chain-after-right](../agda/clients/CA28O/ChainsRight.agda) compares with ordinary search under those decisions. `as-proposal-after` also matches the new automatic variant. Timings for the two installed clients here use preprocessed inputs. The incremental `step-right` needs a fresh key.
- For a long cut chain where nothing pays, reported medians in ms were 6.2 certified, 6.3 automatic, 492 Improved, 491 Client and 685 ordinary, including startup. Improved quick took about 5.7 and left status open. Compare settled replies for this decision. Forty successive decisions took about 19 certified, 22 automatic from scratch and 16 incremental automatic. Fourteen fault controls support non-demand by this build. The Agda argument still exists.

**Defer the separate CA29Q proposal.** Its strongest case is import-only use with no proof and preservation of known quick results. First find a caller that cannot supply evidence and measure its mix of refusals. Of 1,584 bundle requests, 1,404 failed the path test. Of 286 still unresolved, 162 exhausted. A refusal licenses no conversion to cut. Preserve unknown or settle by ordinary search. Avoid the proposed name `OneSearch` since settlement can search again. Tim’s approval covers the certified entry point only.

## Which other proposals to take forward

### Clients and fuel

- [CA29A][CA29A] found the reusable proof rule in `Link.Spine.call-of`. Use it for new clients. The three-numeral wrapper helps change and bundle, but a third real caller should establish the right signature before adding an API or rewriting old proofs. [CAU1][CAU1] remains the guide owner. Keep the tested pin reproducible and prioritise Tim’s first obstacle.
- [CA29B][CA29B] makes repeated replies cheap for the same Improved request. Keep handles private and tied to policy. An unsettled frontier can retain substantial data. Include abandoned handles in memory comparisons.
- [CA29S][CA29S] recovers repeated keys such as in `weighed` when a single consistent path meets every open evidence key. Accept sufficiency. [guard-path](../agda/clients/CA29S/Exact.agda) needs coverage and the price bound, and a key might first be asked in the answer. Reserve necessity for a proof that closes this gap. On the long cut case static evidence took about 183 ms, trying the witness 571 and ordinary search 27.4. Test collecting keys once before considering runtime use.
- [CA29T][CA29T] gives a safe sum for the forced fixed draws even with overlap. With disjoint keys exactness still requires a maximal path reaching the last positive charge. A guard can stop earlier. Omit unused draws and keep dependent bounds separate.
- [CA29R][CA29R] is my diagnostic choice for likely early losses. Doubling then bisecting never repeats a budget and stays below twice the first positive loss. Probe the limit first when loss is unlikely. Keep keys and fuel fixed across the comparison.

### Counting and selection

- [CA29C][CA29C] reduces name comparisons but prices still scan. Reuse the proved write set before picking an index threshold. Keep CA19B’s list default. [CA29H][CA29H] can stop one-shot counting once the rank fits. It also builds the first side once, where CA28H and CA25F build it twice. Its report puts that alone at 596 against 304 ms, so separate the two gains. Keep exact values where subtraction needs them.
- [CA29D][CA29D] establishes both bounds and their equality conditions. Use a supplied forest for a cheap upper bound. Optimising it can cost every pair. [CA29E][CA29E] should next exploit containment as well as empty pairs. If the size of A intersect B equals the size of A, the triple is A intersect C. Equal sizes of A and B alone prove nothing.
- [CA29F][CA29F] is suitable for independent products. Sum hidden alternatives and charge an observed class once. Reorient weights when the signed representative changes. Correlated weights need another interface.
- [CA29G][CA29G] gives one replay for a selected row under coverage. Reuse prefixes for batches while preserving the original decisions and fuel. A requested assignment guides traversal and cannot be installed as free prior decisions.
- [CA29J][CA29J] justifies early decisive replies even while search remains cut. Bind continuation to the request. Exact counting can win near the end. In [raw.csv](../agda/ca29j/raw.csv) the header omits the threshold column. Parsing the quoted rows as plan, threshold, engine, round, ms gives 27 groups of seven and reproduces 229.32 versus 122.22 ms at the deep 2^64 target. Have the original owner correct the writer and header together, preserving samples.

### Sessions, pages and accounting

- [CA29I][CA29I] safely charges 32 sessions of 256 places as 8,192 even when storage is shared. Retain that rule until identity and release are explicit. [CA29K][CA29K] protects every slot’s last frame and replay. Check the obligation **after** the proposed move, bill vetoed work and make no fairness claim. Incremental totals could avoid a scan per command.
- [CA29L][CA29L] identifies the retained starting search as the source of the 113 MB peak at 50,000 transitions. Chunks leave it live. Prefer modest pages for now. Returning (about 0.5 MB) needs rollback credit and can suspend on notice. Measuring (about 0.9 MB) may pay twice on success. Neither may borrow a desk’s final reserve.
- [CA29M][CA29M] allows places back on eviction. Spent visits remain spent, including abandoned work, and exclude comparisons. Combine with [CA29N][CA29N] only under its same-run condition, charging before forcing lazy rows.
- [CA29O][CA29O] separates the next offset, more at current fuel and exhaustion. Bind the intended request even for a zero limit. [CA29P][CA29P] supports builtin natural equality in new recognisers by proof on all lists and a drop from about 914 to 0.94 ms at 10,001 rows. Defer touching the old CA27L recogniser until it has a caller.

## A stronger lower bound to try

For aligned finite images let U count distinct tuples, S sum singles, P sum all pairs and F sum forest edges. CA29D gives **U + F ≤ S ≤ U + P**. The upper bound is exact when every tuple’s occurrences are connected. For images {0}, {1}, {0,1}, parent-before-child order as written permits weight only one. Rooting at the last image allows two and gives the exact upper bound of two.

For each new image choose any forest on earlier images. Add to T the sizes of triples consisting of this image and the endpoints of each selected edge. I propose **S + T ≤ U + P**. Prefixes of the upper forest suffice. Dropping edges is safe.

For a tuple in the new image let r count earlier occurrences and f count edges they induce. It adds 1 + f on the left and r plus one for a first occurrence on the right. At r = 0 both are one. Otherwise f ≤ r − 1, with equality precisely for connected earlier occurrences. Sum over insertions. Taking every triple fails on four identical singleton images since 4 + 4 exceeds 1 + 6.

I checked all 65,536 ordered four-image families on four elements with path edges 01, 12, 23 and triples 012, 013, 123. Both inequalities held, 44,800 lower bounds improved and 50,625 were exact. This finite check motivates CA30D’s general proof.

## Integration and evidence

[CAF16][CAF16] supports splitting the long study job, with a runner cost. The matched three-to-five comparison improved whole time from 1,307 to 1,012 seconds while aggregate study time grew from 3,241 to 4,010. The six-job simulation improved the median but worsened p90. #1152 already installed six. The [integration log §3.24](integration/merge-log.md) has only four sampled groups under that arrangement. Keep six for observation, track tail and cost separately and defer any further workflow change.

I reviewed reports, traces and selected sources and recalculated timing groups from recorded CSVs. Timings and proof checks are Claude’s reported runs. I did not rebuild Agda or rerun benchmarks.

[CA29A]: reports/REPORT-CA29A.md
[CA29B]: reports/REPORT-CA29B.md
[CA29C]: reports/REPORT-CA29C.md
[CA29D]: reports/REPORT-CA29D.md
[CA29E]: reports/REPORT-CA29E.md
[CA29F]: reports/REPORT-CA29F.md
[CA29G]: reports/REPORT-CA29G.md
[CA29H]: reports/REPORT-CA29H.md
[CA29I]: reports/REPORT-CA29I.md
[CA29J]: reports/REPORT-CA29J.md
[CA29K]: reports/REPORT-CA29K.md
[CA29L]: reports/REPORT-CA29L.md
[CA29M]: reports/REPORT-CA29M.md
[CA29N]: reports/REPORT-CA29N.md
[CA29O]: reports/REPORT-CA29O.md
[CA29P]: reports/REPORT-CA29P.md
[CA29Q]: reports/REPORT-CA29Q.md
[CA29R]: reports/REPORT-CA29R.md
[CA29S]: reports/REPORT-CA29S.md
[CA29T]: reports/REPORT-CA29T.md
[CAF16]: reports/REPORT-CAF16.md
[CAU1]: reports/REPORT-CAU1.md
