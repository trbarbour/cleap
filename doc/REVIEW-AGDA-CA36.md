# CA36 review and recommendations for CA37

[Dispatch](TASK-AGDA-CA37.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA35.md)

[Main through #1632](https://github.com/trbarbour/cleap/tree/d9903a84b871aaf2d4d1d959928b16f54725d6b1) includes #1571, CA36A–T, CAF23 and the latest guide. Keep the installed defaults. My priorities are to correct the interpretation of the fourth-order test, make guard selection affordable and give a reader a safe way to continue a saved search.

## A named five is a question

[CA36E][CA36E] proves an exact fourth-order formula when no tuple belongs to five blocks. [CA36R][CA36R] proves safe limits, bounded payments and no repeated payment under its ledger premises. **The inference in the [CA36R trace](trace/CA36R.md) from naming five to failure of the formula is too strong.** The theorem `five-right` gives a witness for each four-subset. Those witnesses may differ. The [comparison program](../agda/ca36r/run.py) checks the same weaker condition. Keep the theorems and qualify the prose and diagnostics.

Take four visible bits and five blocks, each defined by one equality. Use x = 0, x = y, y = z, z = w and w = b. I checked all 16 rows and all intersections for both values of b. For each proper subset of k blocks the intersection size is 2^(4−k). Each four has one row.

| b | Five together | Union | S₁ − S₂ + S₃ − S₄ |
| --- | ---: | ---: | ---: |
| 0 | 1 | 16 | 15 |
| 1 | 0 | 15 | 15 |

Both have the same proper counts. A direct fivefold solve distinguishes them. For a family of exactly five, add that count to the fourth-order sum. In a larger family one empty five removes just that obligation. A single positive five disproves exactness of the formula but the client may still know the number by other means.

### Independent check

I reimplemented the [held-out generator](../agda/ca36r/run.py) in Python 3.12 using the [CA33E pool](../agda/ca33e/run.py) with seed 3601 and the subsequent draws with seed 3600. I enumerated assignments, projected to sets of visible rows and counted each row once per block occurrence. Retain the first 3,000 families with maximum multiplicity at least four. Widths are 3–5 and a freshly generated block can have three conditions, despite the narrower generator docstring.

| Maximum multiplicity | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Families | 1,459 | 1,042 | 413 | 79 | 7 |

I reproduce 1,542 families with a five whose every four overlap, as in the standalone test. **1,541 have a genuine fivefold overlap.** Sixteen families have at least one misleading group, including fifteen that also have a real overlap elsewhere. Family 311 (one-based) has maximum multiplicity four. Blocks 0, 1, 4, 5 and 6 (zero-based) trigger the test. For reproducibility its eight decimal masks in order are `168428805, 16776960, 855638016, 178260640, 3284386755, 65535, 3425946675, 12336`, with the visible tuple read as a binary row index and bit 0 denoting row 00000.

The client already counts 1,618 families. The fourth-order pass settles another 476 of the 1,382 left open. Keep the other **906** labelled “five named”. The aggregate comparison does not say whether family 311 gets past the client. Keep the 18,324 of 19,548 result on the three-bit study separate. Its representatives are weighted and the held-out population was selected for overlap.

### Detect common rows before paying for fours

Inside a five-subset take the intersection P of r of its blocks. Write m = 5 − r. For the remaining blocks B, if

**Σ |P ∩ B| > (m − 1) |P|**

then a row lies in all five. If there were no common row, each row of P would contribute at most m − 1. More precisely the positive excess is a lower bound on the common count. Use exact counts, or certified lower bounds on the left and an upper bound on the right. Equality alone is inconclusive.

| Available counts | Families detected by trying every anchor of this size |
| --- | ---: |
| Singles and pairs | 249 |
| Pairs and triples | 1,395 |
| Triples and fours | 1,538 |

These are my full-information counts on the same 3,000 families. They overlap. Do not add them or infer a saving of 1,395 client calls. A pair anchor needs just three triple lookups besides the pair. Test known entries first. Measure scanning cost against saved fourth solves and any lost tightening of the lower limit. Allow a caller seeking tighter bounds to continue.

## Which counting proposals to pursue

- **Accept the budgeted direct count as a private experiment.** On twelve rings the direct method that skips empty intersections took 56 ms versus 232 ms for client plus fourth pass. With nine overlapping blocks it took 12,958 ms versus 86 ms to return bounds. These are whole processes answering five times. Preserve partial bounds, limit work explicitly and never start exponential enumeration implicitly.
- **Keep [CA36F][CA36F] grouping by frequency for batches with reuse.** Sixteen requests sharing a triple benefited especially with long hidden chains. Check grouping overhead and the cost of regrouping after a partial turn. Greedy selection has no optimality guarantee. Use [CA36G][CA36G] for sparse lower-bound agendas. Only discard a pair globally when its mass is zero in every term.
- **Use [CA36D][CA36D] for a final look.** Eight probes in twelve regions gave 92–96 as predicted. For repeated looks use [CA36H][CA36H] with [CA36S][CA36S]. At 192 looks the reported time fell from 1,210 to 479 ms. A single delayed look raised live data from 0.9 to 6 MB in that example. Try independent regional probes and force enough state to avoid a backlog.
- **Keep the intersection of all reported intervals.** CA36D’s “never wider” compares two readers at the same state. Repeated regional readings widened in 2,112 weighted cases. [CA36K][CA36K] also shows a queue payment can change the greedy upper-bound plan and lose 15 in favour of 15–16. Keep the best plan seen. Batching is cheaper but can skip an informative intermediate look even with the same payments.
- **Retain [CA36L][CA36L] for imports.** The one-entry adapter preserves the queue’s behaviour but rebuilding the six-order view cost 1.4–3 times as much time and up to ten times the live data. Keep the existing hot path. Test direct indexed lookup only on large ledgers.

## Dependent queries

[CA36A][CA36A] closes the order-dependent refusal for written exclusions. It removes all copies and preserves existing successful routes. Its refusal covers this presentation class. `Wider.decide` already answers the broader existence question. The missing step is to turn a positive decision into an executable plan. [CA36C][CA36C] gives a separating branch for each failed single-depth answer. Multiple answers require a separate decision procedure.

[CA36B][CA36B] uses the existing target test behind a guarded tree. Keep CA19F.Program unchanged. [CA36Q][CA36Q] preserves earlier supported replies and newly supports 196 of 3,000 random requests. **Keep the helper explicit.** With x up to 2 and a long final draw, 301 ms became 38 ms. With x up to 20 the selected search went from 216 to 274 ms. For 92 targets sharing a selection, ordinary took 2,059 ms and pruned took 8,206 ms. Selection alone allocated 4,284 MB at bound 40. Replace repeated comparisons of meanings first and test a helper rule on fresh workloads.

[CA36P][CA36P] gives a useful private path for supplied numerals after initial answers. CA35A only needs the number passed to the route. GivenAmount needs the shorter key list too. A computed target settled by decisions still follows the computed route. **Defer changing GivenAmount** until an end-to-end caller shows a need. Keep #1563’s named interface.

## Saved searches and decisions for Tim

**Keep the display fixed today. Prefer the optional [CA36I][CA36I] envelope before the first application stores searches across releases.** [CA36T][CA36T] now proves a common reading across many stops under the history premises. Its changed-client control corrupted 22 of 100 screens. The eight-stop timing ranges overlap. This supports the design. There is no identified cross-release user yet. Leave adoption to Tim.

Require an explicit declaration of the old layout or refuse untagged input. First wrap without changing the layout. Only later change new sessions while continuing old ones in their recorded layout. Removing the envelope on rollback is safe for a combined display only if the old renderer agrees. The theorem concerns signs, with string assembly and line framing still tested. The envelope alone cannot detect an older valid continuation.

- [CA36J][CA36J] requires the latest successful text, enough calls for the cumulative last number and preservation of that text on failure. Give these rules an exercise in the guide.
- [CA36M][CA36M] justifies planning from an already observed prefix. A guessed end or a hidden observed end can lose minimality. Avoid collecting a trace solely for planning.
- [CA36N][CA36N] preserves refusal priority with one validation pass. Prefer it for strict private reads and retain normalisation for conversion. Resolution still has quadratic walks. Keep version 3 private.
- [CA36O][CA36O] distinguishes an undecided policy from a zero grant. Retain the extra final call allowance. Step counts alone leave integer size and producer effort open.

## CI and usability

[CAF23][CAF23] has been overtaken by its own landings. Updated weights (#1599), three roots shares (#1623) and fourteen study jobs (#1632) are all in [main](../.github/workflows/ci.yml). [The #1632 run](https://github.com/trbarbour/cleap/actions/runs/52915896337) passed. Keep this configuration and observe at 3,600 files or any Agda job reaching 1,600 s. Measure queue delay separately. Drop the proposed historical proof moves. Whole-job measurements did not confirm the earlier projection. Retain [I48](trace/I48.md)’s long-diagnostic fix (#1611).

[CAU1][CAU1] completed steps 1–9 on the fresh emulated NixOS guest, including the two long proofs, 39 printed lines and five expected refusals. The optional tenth step uses a separate checkout. Keep [the guide](GETTING-STARTED-AGDA.md) pinned. The 10⁷ computed experiment ran out of memory. Use the evidenced numeral in the tutorial.

**Scope.** I checked landed reports, traces, inventories, selected Agda definitions and drivers, batch heads and CI configuration. I recalculated selected medians from the CA36Q and CA36R samples and ran the finite checks above. I did not rebuild Agda, rerun the benchmarks or repeat the guest trial.

[CA36A]: reports/REPORT-CA36A.md
[CA36B]: reports/REPORT-CA36B.md
[CA36C]: reports/REPORT-CA36C.md
[CA36D]: reports/REPORT-CA36D.md
[CA36E]: reports/REPORT-CA36E.md
[CA36F]: reports/REPORT-CA36F.md
[CA36G]: reports/REPORT-CA36G.md
[CA36H]: reports/REPORT-CA36H.md
[CA36I]: reports/REPORT-CA36I.md
[CA36J]: reports/REPORT-CA36J.md
[CA36K]: reports/REPORT-CA36K.md
[CA36L]: reports/REPORT-CA36L.md
[CA36M]: reports/REPORT-CA36M.md
[CA36N]: reports/REPORT-CA36N.md
[CA36O]: reports/REPORT-CA36O.md
[CA36P]: reports/REPORT-CA36P.md
[CA36Q]: reports/REPORT-CA36Q.md
[CA36R]: reports/REPORT-CA36R.md
[CA36S]: reports/REPORT-CA36S.md
[CA36T]: reports/REPORT-CA36T.md
[CAF23]: reports/REPORT-CAF23.md
[CAU1]: reports/REPORT-CAU1.md
