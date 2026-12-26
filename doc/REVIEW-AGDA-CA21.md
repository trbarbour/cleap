# Cubical Agda review after #724

[Next studies](TASK-AGDA-CA22.md) · [Handover](HANDOVER-AGDA.md)

**Address the audit gap first.** Keep the present combined import check. Prototype a rule against project declarations of primitives and builtin bindings before deciding whether to change CI. On the client side, the evidence now favours an optional counted request for both stores. Keep existing callers working and make the cost of using the new reply part of its acceptance test.

## Scope

The [#746 tree](https://github.com/trbarbour/cleap/tree/cf83846ae29528ce7e2e739ab03a8aba67974fe8) includes the CA20H repair and CA20B, F, D and L in [#728](https://github.com/trbarbour/cleap/pull/728). I checked the four heads in that batch against the [earlier review](REVIEW-AGDA-CA20.md). CA20A, G and M were still pending at inspection. G retains its individual landing. No new study starting immediately needs those changes.

The reports linked below are **provisional**, pinned to the revisions inspected. I checked the reports and traces against selected implementation and theorem files, read the audit trial and recomputed the timing comparisons indicated below. I did not run the Agda compiler or repeat the experiments. CA21H, I, J and M had no visible report at inspection. Preserve their assignments.

## CAF8 and the trust boundary

[CAF8][CAF8] deserves two separate decisions.

**Recommend closing the gap in both audit classes.** The [last paired test](https://github.com/trbarbour/cleap/blob/5ac5bbe79c888877cd33ab1295230f31c4bc4aed/agda/caf8/recorded/roots.txt) passes both gates with a local declaration of `primForce` in core. Checking imported module names cannot exclude a declaration made in the module itself. The authors report no such declaration in the study. This is a failure to enforce the intended evaluation boundary. It supplies no example of a false theorem.

I favour the proposed prohibition of primitive declarations and builtin bindings in audited project modules. Keep the approved imports of Agda's own modules, including Strict in support only. Check semantics where possible. A search for a word in source text can condemn a comment and miss a declaration made through another path. Require a candidate detector to cover imported dependencies as well as roots and to explain any residual reliance on syntax. Tim should decide on the policy with the trial results. Meanwhile, explicitly check new audited modules for such declarations in review.

**Defer adopting the split.** I credit the 48 differential cases and the separate failure controls. [The trial](https://github.com/trbarbour/cleap/blob/5ac5bbe79c888877cd33ab1295230f31c4bc4aed/agda/caf8/split.py) rederives the plan, checks exact worker membership, compares shared facts and runs the global gate. The duplicate builtin example shows that accepting two closures separately can still miss a joint import error. The conservative `apart` test may reject a valid pair. Removing the known example would not establish that every joint check is covered.

There is a second distinction in `believed`. The workers' toolchain identifiers must agree with each other. The verdict does not independently compare them with an expected derivation derived from its checkout. The workers compute the identifier on their clean copy. That is useful evidence under the stated trust assumption. Before distributing the trial, test two **matching** stale identifiers and specify who establishes the expected one. Bind evidence to the selected run and attempt as well as the source, base, roles and pin. Trust in the workers themselves remains explicit.

### Performance evidence

I recomputed the following from [three local rounds](https://github.com/trbarbour/cleap/blob/5ac5bbe79c888877cd33ab1295230f31c4bc4aed/agda/caf8/recorded/time.tsv) and [38 hosted runs](https://github.com/trbarbour/cleap/blob/5ac5bbe79c888877cd33ab1295230f31c4bc4aed/agda/caf8/recorded/hosted.tsv).

| Quantity | Seconds |
| --- | ---: |
| Local median combined audit | 755.8 |
| Median of the slower worker plus verdict, paired by round | 508.4 |
| Hosted mean maximum recorded job duration | 796.3 |
| Model with CAF7 alone | 749.6 |
| Model with split alone | 739.1 |
| Model with both | 629.5 |

The local jobs were measured separately. The parallel figure assumes they can start together. The sum of the three per-job medians is about 999 seconds, roughly 32% more runner time. The report's opening memory column describes typical peaks. The largest recorded gate and first-worker samples are 6,132 and 5,338 MB. Allow for these when sizing jobs.

For the last three rows I used [the model](https://github.com/trbarbour/cleap/blob/5ac5bbe79c888877cd33ab1295230f31c4bc4aed/agda/caf8/model.py) with 60 seconds of setup, the same speed for both workers, 20 seconds for the verdict and a 120-second source saving where applicable. Roots finish last in 19 runs and the studies in the other 19. Either change alone leaves half untouched. This supports testing the combination. It does not establish a hosted saving under queueing, artifact transfer or retries. If only one change is feasible, I would trial CAF7 first because it leaves joint audit collection intact.

## What a stored number means

[CA21A][CA21A] (#731) projects both counted replies to `more-in` and accounts for work against CA20K. Keep the operation additive. A wrapper that rebuilt the reply turned 2,047 node entries into 6,141 despite an opaque inner call. Use the tested opaque wrapper here. Require call counts for representative consumers, including ones that repackage the result. Opacity is a technique on this pin, not a general cost theorem.

[CA21B][CA21B] (#748) establishes arbitrary save points for the list client. Use the tree builder and release the live session over a long idle interval. Hold the session while paging if memory permits. With a gap of 32,781 transitions and pages of 1,000 the reported 560,781 follows directly by adding 1,000 times the sum from 1 to 32. Restarting after each eighth page adds just 80,000. The memory advantage concerns retention between pages. Do not promise a smaller peak.

**Keep the exact count on disk.** [CA21C][CA21C] (#741) and [CA21D][CA21D] (#743) answer different questions. For a search of total length N after exhaustion, N + 1 can reproduce later replies because extra steps do nothing. C's `Right` admits it. D must reject it as an impossible recorded expenditure. Before exhaustion C requires exactly the spent number. For the general converse retain the empty-history and idle-zero assumptions where used. Faithfulness on all histories concerns replies. A physical work counter and equality of certified origins each need their own evidence.

Use D's pending state for external numbers. Preserve query identity, input, first limit, ordering and transition version. Limit digits, work per call and total work. Pending gives no proof of invalidity. The transition bound excludes the cost of arithmetic, a large reopening, delivery of deferred work and reversing answers. A server discarding old pages should investigate avoiding their construction altogether.

## Which rows a caller can see

- [CA21E][CA21E] (#729) gives exact counts at a fuel. If W assignments win and H halt, eventual wins lie between W and W + H. H counts unresolved assignments. It does **not** count missing successes. In the report's mixed example at fuel two, two rows halt and only one additional row eventually wins. Keep all three counts and the coverage hypothesis.
- [CA21F][CA21F] (#736) proves the proposed converse and improves its scope. A paid split on an omitted key duplicates a row, so literal equality itself forces the needed local coverage. A split where fuel runs out imposes no order condition. Offer the decision for the full table. If it fails, promise a permutation only with independent coverage. An unrequested open root, one unit of fuel and an empty request produce two empty rows against one.
- [CA21G][CA21G] (#738) gives rank and selection on the full covered table. Equal half sizes follow because both branches retain failures and halts. A successful-only selector cannot halve blindly. At higher fuel, the third and later choices can change ranks within a former halt. Store the assignment for stable identity or include the fuel and order with its position. The width-256 controls are useful operation counts. They exclude the repeated key lookups inside `need`.

## Generated clients

[CA21K][CA21K] (#752) makes a convincing case for repairing both clauses of CA19F.quick after integration. Keep one match on the hinted report and protect the ordinary route too. The inner CA20H repair and the outer match solve separate problems. I regrouped the [K](https://github.com/trbarbour/cleap/blob/5ee313143fab7209117d6d2b8db3ec56035e7e03/agda/ca21k/raw.csv) and [L](https://github.com/trbarbour/cleap/blob/dd92ba64d64b990f8639a04acb9b196c659e55ba/agda/ca21l/raw.csv) samples into 84 and 114 groups of seven timed runs. With the inner repair, the joint payment median fell from 271 to 207 ms. For answers alone it was 72.4 versus 71.8 ms. The primary gain comes when both fields are used.

[CA21L][CA21L] (#751) proves equality of the actual ordered key list. That protects the interpretation of solver positions. Combine indexed gathering with CA20F's smaller support in a private client. Test solver indexing independently. The reported root refutation takes 8.7 ms for gathering alone and 9.1 for both indexes, within the reported spread. Small lists also allocate more. Do not assume every extra index pays.

[CA21N][CA21N] (#745) derives separation from the translation relation. Keep `Own`, `Holds` and `Foreign-to` explicit at open calls. A positive verdict for a plain number cannot be cached for all lifted arguments. Its client gives every right call a fixed limit. The next proof should feed its certificate into CA20L's actual remaining-budget product, including failed paths and spare fuel. Leave registration unchanged until then.

[CA21O][CA21O] (#732) supplies the missing source evidence. Cite `fee-yields` for the correspondence with arithmetic, `certified` at arbitrary fuel, and `found` for the complete ordered list. Compose with CA20M only after both land. Keep the two-query translation local. The success of a generated compatible certificate does not change the status of full Cubical compilation.

[CA21A]: https://github.com/trbarbour/cleap/blob/125629da1bcdae70f6e35420c6278b45e9bcfb8b/doc/reports/REPORT-CA21A.md
[CA21B]: https://github.com/trbarbour/cleap/blob/6207d4d1b7b5374dfaeb4ec73c7904e26115021e/doc/reports/REPORT-CA21B.md
[CA21C]: https://github.com/trbarbour/cleap/blob/4da90fb46d43425bae0559d823b4a645bcaafdf4/doc/reports/REPORT-CA21C.md
[CA21D]: https://github.com/trbarbour/cleap/blob/55be206f0201a2026850c173d93a4b01f0d62646/doc/reports/REPORT-CA21D.md
[CA21E]: https://github.com/trbarbour/cleap/blob/525be9f3c79f88e89cf29c4848703c04025cb13f/doc/reports/REPORT-CA21E.md
[CA21F]: https://github.com/trbarbour/cleap/blob/37db5661cf1164c98b4393c2499cadbd526c3269/doc/reports/REPORT-CA21F.md
[CA21G]: https://github.com/trbarbour/cleap/blob/11cc80c0a730639e36046c143bc553f1cbb1a417/doc/reports/REPORT-CA21G.md
[CA21K]: https://github.com/trbarbour/cleap/blob/5ee313143fab7209117d6d2b8db3ec56035e7e03/doc/reports/REPORT-CA21K.md
[CA21L]: https://github.com/trbarbour/cleap/blob/dd92ba64d64b990f8639a04acb9b196c659e55ba/doc/reports/REPORT-CA21L.md
[CA21N]: https://github.com/trbarbour/cleap/blob/ddd3c726959ce834f55d88894546951efe23b74f/doc/reports/REPORT-CA21N.md
[CA21O]: https://github.com/trbarbour/cleap/blob/2ea08ca14131ac3eaa7525621ca47cdfed92ad5a/doc/reports/REPORT-CA21O.md
[CAF8]: https://github.com/trbarbour/cleap/blob/5ac5bbe79c888877cd33ab1295230f31c4bc4aed/doc/reports/REPORT-CAF8.md
