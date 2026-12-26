# Cubical Agda review of CA20

[Dispatch and acceptance tests](TASK-AGDA-CA21.md) · [Handover](HANDOVER-AGDA.md)

**Build an executable checkpoint client next.** The landed results now connect a measured request, a sufficient statistic for continuation and a theorem about changing stores. Test the composition before changing the shared session. In parallel, turn the assignment proofs into operations a caller can actually use, especially counting and selecting a row without constructing the table.

## Evidence and integration

The fixed [#708 tree](https://github.com/trbarbour/cleap/tree/c48309a1e6ad5744a1ea54d5d133a3edde6903cf) contains [C][C] and [E][E] through [#702](https://github.com/trbarbour/cleap/pull/702), then [I][I], [J][J] and [K][K] through [#708](https://github.com/trbarbour/cleap/pull/708). I matched the member heads against the batch records. The other results below are assessments of particular revisions. Their PR numbers and short heads at inspection were

| Payment | Plans | Guard support | Repairs | Product |
| --- | --- | --- | --- | --- |
| A #718 `01c73d42` | B #706 `9388a4a3`, D #717 `f400ad29` | F #707 `70486352` | G #715 `4b9591c1`, H #703 `9f2ddee9` | L #721 `e0cb5734` |

The report links point to the reviewed revisions. I compared reports and traces with selected Agda definitions and proofs. I regrouped A, I and L's recorded samples into 88, 15 and 46 groups of seven timed runs, excluding I's warm-ups. The figures below are medians. I did not rerun Agda or the compiled experiments. Keep measurements on the original versions, especially across G and H.

## What a checkpoint promises

[CA20I][I] derives actual work from the unused quota. [Exact](../agda/clients/CA20I/Exact.agda) proves projection to the old reply and addition over histories. This is a good candidate for an additional operation. First do the same for the compressed loop and check a real caller. The unoptimised control that names a reply in a let took 6,141 node entries against 2,047 with one match. A theorem about projections cannot rule that out. The [timed list client](../agda/ca20i/recorded/raw.csv) took 501.55 ms against 468.95 ms for one large request. I would budget for some overhead. The unit is a transition and one transition can reopen a whole round.

[CA20J][J] improves on the proposed T + 1 demand. With a fixed tree, first limit and transition rule, demand T within quota T suffices. [Checkpoint.needed](../agda/clients/CA20J/Checkpoint.agda) is a particularly useful minimality result. If two histories leave different amounts of work, probe with demand and quota equal to the smaller remainder. One session is exhausted and the other is cut. Thus any mark predicting all future statuses distinguishes the two. This says nothing about byte size or a caller interested only in the next value.

For an external T use the checked reader. For T positive it tests exhaustion after T − 1 before taking the last step. Testing only the final status would conflate the last valid number with an overrun. Even perfect range checking accepts another valid history's number. Carry the query identity, inputs, first limit, order and transition version separately. Keep a live session for repeated paging. Replaying prefixes of lengths 1 through n costs n(n+1)/2 transitions.

[CA20K][K] proves portability for the **older** mark. [Stores.same-count](../agda/clients/CA20K/Stores.agda) and agreement on every request history suggest a short proof for J. Append any test requests to the single replay request, use faithfulness on that whole list, use J on the reference, then transport the original history plus the same tests back. This avoids equating internal states. Check origins separately at equal absolute places. Keep the transition version across a representation change only with evidence of compatibility. K's repeated answer after changing the reopening charge rules out migration on answer order alone.

## Three different lists

[CA20C][C] establishes a partition at **every** fuel for covered requests, including repeated and preset keys. [Ends](../agda/clients/CA20C/Ends.agda) records open draws and includes failure and halt. [Order](../agda/clients/CA20C/Order.agda) compares total rows, including those outcomes. The satisfying correspondence at exhaustion uses successful occurrences paired with completions. A list of returned values forgets both pieces of information.

I expect a converse to the sufficient order condition for the full table. At the first paid split on a later open key j while i is first, choose rows with (i,j) = (1,0) and (0,1), agreeing on the prefix. Path order places the former first and request order puts it second. Both rows exist even if one branch fails. At zero fuel an open root never splits, so demanding the same condition of its entire subtree would be too strong. Filtering failures can also remove the witness. Prove the bounded statement before offering an order test.

[CA20E][E] correctly multiplies **inside** the sum and retains the path tag. [Readout](../agda/clients/CA20E/Readout.agda) and [Fuel](../agda/clients/CA20E/Fuel.agda) justify reporting the delivered count together with status. Unique ownership of common rows separates positions. Within one position the private enumeration needs its own uniqueness proof. After hiding bits the same visible row may occur many times. Keep the distinct common key hypothesis here even though C allows aliases. Extend first to nonuniform weights, then consider a shared count operation.

[CA20B][B] makes the shared walk the preferred plan evaluator for further studies. Keep the flat evaluator as specification and compare guard translations through ordered rows. On 256 blocks, 255 split inspections replace 2,048, with **equal** solver calls. That is no bound on lookup time or solver cost. [CA20D][D] justifies in-place expansion with equal extra fuel for every wait. Retaining one debt for a partly paid fixed block is sound because the store emits no rows until payment completes. One such wait can represent many halted ends of C. To relate them, partition the completions represented by that wait. Counting wait records would give the wrong answer. Preset splits also appear in D's route but are absent from C's open-draw route. Drop them using the incoming decisions before comparing positions.

## Which computations to keep

| Workload | Reference ms | Alternative ms | Decision |
| --- | ---: | ---: | --- |
| [A samples](https://github.com/trbarbour/cleap/blob/01c73d4220372634da5c9028dfe28fd154ee0732/agda/ca20a/raw.csv), target 120, bounds 120 and 60, fuel 180 | 1481.11 | 174.07 | Use the indexed answers and direct status together for this client |
| [L samples](https://github.com/trbarbour/cleap/blob/e0cb57346dc377d4a0fb8c2bd058aee4af2bd92d/agda/ca20l/recorded/samples.csv), loose 60, limit 120 | 1325.3 | 36.5 | Compute the independent right side once for full consumption |
| Same, limit 180 | 1351.6 | 37.4 | Preserve the actual remaining budget of each caller |

[CA20A][A] isolates the important combination. Index plus settlement took 4728.22 ms, direct status without the index 974.83 ms. Use the rule alone for status. Keep the reference available for weak guards and small inputs. First-answer cost is still open. There is no basis here for a universal threshold. The fee query needs a separate proof.

[CA20M](https://github.com/trbarbour/cleap/blob/d2578faf1c04b190713e0ce10d457b10723498ce/doc/reports/REPORT-CA20M.md) appeared during review in #725 at `d2578faf`. I checked its trace, Right, Client and Status against [CA18B.Fee](../agda/clients/CA18B/Fee.agda). Accept the direct price b + c for this generated fee tree. The sum asks for both draws, their supplies are apart, bounds are known and subtraction reads through to the end. The second use of y in (y + suc y) + x is free. The Boolean test suffices inside this construction. It cannot establish separation by itself. Keep settlement when certification fails. For the partial guard 1 + x with both bounds two, target nine costs two and target one costs four because y is needed only after success. A failed certificate does not refute the formula for an individual input.

M's `fee-right` ends at search of `tree-of`. The existing source and tree equations identify the generated terms but leave the all-fuel semantic certificate and the arithmetic interpretation as distinct obligations. Address both against CA18B directly. Do not extrapolate A's timing to a tree that reads y first.

[CA20F][F] supplies a stronger answer than expected. Restrict the hint to the sum's support. The same support can certify a skipped subtree **because that subtree cannot reach the later draws**. The walked portion still observes its own cuts. A global shortcut using just the sum's price fails on `carried`. Retain the exact shape hypothesis, both package equations and generic settlement. Measure the price of collecting support. The reported 35,220 comparisons for 40 keys make a separate index experiment worthwhile.

[CA20G][G] and [CA20H][H] merit separate landings after their checks. I accept G's departure from the opaque helper requested in the brief. Definitional transparency preserves the old proofs. The private application helper currently also preserves sharing in compiled code. That second property depends on the compiler. Repeat the mutation tests at pin changes. G reports 141 down to 47 advances, H reports 29,258 down to 9,754 entries. H leaves a separate duplicate call in [CA19F.quick](../agda/clients/CA19F/Package.agda). Use the whole route for a settled outcome and study a private repair to quick. Measure outer invocations separately from work inside each one.

[CA20L][L] supports a local product with evidence of independence. Keep the maximum price across failed paths too. With one success at cost one and failures at cost two, omitting failures gives a false exhausted status at one. A compiler should derive separation from supplies **and the keys of arguments**. Two distinct supplies can both receive the same open argument. Retain the checked fallback. At limit two the product lost even on this family. Leave the general cache closed.

## Outstanding audit report

CAF8 was absent from the reviewed tree and no matching PR or branch was visible at inspection. Keep the existing owner. For [CAF8](TASK-AGDA-CA20.md#caf8) retain [CAF7](reports/REPORT-CAF7.md)'s recommendation to keep CI unchanged. Require exact root and role reconciliation, failure on stale or missing worker evidence, and measured end-to-end cost including duplicate work. These are review criteria only. Revisit the report when available.

[A]: https://github.com/trbarbour/cleap/blob/01c73d4220372634da5c9028dfe28fd154ee0732/doc/reports/REPORT-CA20A.md
[B]: https://github.com/trbarbour/cleap/blob/9388a4a3982b2d18b3032ff7d01e279f9ca95623/doc/reports/REPORT-CA20B.md
[C]: https://github.com/trbarbour/cleap/blob/cf0ac2a2ffcb5a58ef493aeb7e89190f8013d2a4/doc/reports/REPORT-CA20C.md
[D]: https://github.com/trbarbour/cleap/blob/f400ad29948ce8eccca04033fb27b64400fdd171/doc/reports/REPORT-CA20D.md
[E]: https://github.com/trbarbour/cleap/blob/22a7ebfa8e8798662fd074b40f9498498a3d3979/doc/reports/REPORT-CA20E.md
[F]: https://github.com/trbarbour/cleap/blob/7048635220f73796a25b1cc2530ae91289eeb264/doc/reports/REPORT-CA20F.md
[G]: https://github.com/trbarbour/cleap/blob/4b9591c1f4c457be2bacd8d6b488444079d46ee6/doc/reports/REPORT-CA20G.md
[H]: https://github.com/trbarbour/cleap/blob/9f2ddee9f4331c914c710ae66bad7975d1052fe4/doc/reports/REPORT-CA20H.md
[I]: https://github.com/trbarbour/cleap/blob/b80532fe6351fa94fc0b55e058b82917ba3210d2/doc/reports/REPORT-CA20I.md
[J]: https://github.com/trbarbour/cleap/blob/cdd7e240f364424c61ffbf866657b828dc0a8186/doc/reports/REPORT-CA20J.md
[K]: https://github.com/trbarbour/cleap/blob/e4f839407825fb0257aea03f1d2dbe54f9186953/doc/reports/REPORT-CA20K.md
[L]: https://github.com/trbarbour/cleap/blob/e0cb57346dc377d4a0fb8c2bd058aee4af2bd92d/doc/reports/REPORT-CA20L.md
