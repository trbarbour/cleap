# CA39 interim review and CAF26

2 January 2027 · [Dispatch](TASK-AGDA-CA40.md#dispatch) · [Handover](HANDOVER-AGDA.md)

**Prioritise a cheap exact refusal and a proof of what a minimum guard preserves at low fuel.** Keep direct counting first for exact answers, the named capped option for distinct visible rows and one thread for usability. Leave public behaviour unchanged.

## Evidence and outstanding work

I compared reports, traces and selected definitions against [main through #1812](https://github.com/trbarbour/cleap/tree/5db1ff213bb5bfdeff0ac48fdbcfa8a06a493f42) and individual PR heads. Report links below freeze those versions. I ran the independent finite check below. Agda results, compiled measurements and CI observations are the authors’ evidence.

| Main includes | Reports and originating PRs |
| --- | --- |
| #1777 | [CA39A][] #1764, [CA39B][] #1765, [CA39G][] #1766, [CA39I][] #1771 |
| #1792 | [CA39L][] #1775, [CA39P][] #1782 |
| #1803 | [CAF26][] #1789, [CA39D][] #1795, [CA39C][] #1797 |
| #1808 | [CA39H][] #1802, [CA39J][] #1804 |
| #1812 | [CA39E][] #1807 and [CA39F][] #1810, both merged during review at the heads examined |

| Outside that base | Reviewed head | Treatment |
| --- | --- | --- |
| [CA39K][] #1811 | `81d81c7042` | Provisional |
| [CA39M][] #1814 | `9fd4758221` | Provisional |

Keep N and O with their owners. No result assumed for either, for Q–T or for a new CAU1 exercise. [Existing briefs](TASK-AGDA-CA39.md#after-landing) retain priority. Q, R, S and T now have their required landings. Check actual integration and local assignments before starting any of these.

## Minimum guards and replies

**Use A to decide feasibility.** The minimum counts deletions in the triangle before evaluating the bundle. Even arbitrary repeated and out-of-range guards cannot improve it. At bound 30 the condition y = 1 retains 494 pairs and deletes 464. The empty condition needs one deletion. Padding for an at-most-two decision gives no licence to reorder successes.

**Keep B as a cheap sufficient refusal.** Three forced positive stops missing in another active row rule out two guards. Zero cannot witness such a stop. The reported bound-30 selection median fell from 845.29 to 11.94 ms, yet a missed refusal at 40 still used 8.80 GB of allocation and 4.19 s. Prioritise CA39Q’s complete refusal test. Measure through the caller, including misses and the earlier single-guard search.

**Respect C’s caller order.** Names and written exclusions retain priority. The proof relating the ordered enumeration to quick-two and the proof about moving a common last stop answer different questions. Applying the moving lemma to every minimum still needs the classification of survivors. With a free last depth the largest stop gives the lexicographically earliest extras in the two-guard fallback. A compulsory positive stop at that depth cannot move. Require the exact selector result for Q, or optimise refusals alone.

**P rules out arbitrary substitution.** Keeping (2,1), (2,0), (0,0) at target zero, z bound zero and fuel two, the guard (1,0) exhausts and (2,2) cuts. Both show nothing. A second example changes the rows while both cut. Both conditions already admit names. Equality on exhaustion (in particular at fuel ≥ 2b+c) survives. The live fallback asks a narrower question.

### Why minimum choices may agree at every fuel

Here is my argument for the ordinary beside-search with empty initial decisions, fixed b, target and z bound c. It remains to connect it formally to the search definitions.

1. For nonempty H let X be its active x values, L the largest demanded x−y including terminal zeros, and D the depths demanded by positive y. In row x set t = min(x,L). Every fit covering H has all D depths below t and at least one survivor at or beyond t. A attains all these lower bounds together. A minimum has exactly X, exactly that prefix in each row and exactly one final survivor. Any excess would require another deletion.
2. A wanted final survivor is fixed by H. Otherwise changing the survivor changes only a rejected label. Thus both the descending rank of each wanted pair and the complete branching shape are fixed. For empty H every minimum keeps one pair and rejects it.
3. On a draw with n survivors, rank i starting at zero costs min(i+1,n−1) questions. Add the x, y and z costs. The same wanted triples pass each fuel threshold in the same order, preserving repeated outputs. Even unwanted pairs traverse the same z draw before filtering. The maximum cost over **all** paths is fixed, so the cut flag should agree too. This last step requires the actual post-draw filter and exhaustion semantics. Earlier pruning or supplied decisions require separate proofs.

This would establish reply equality only. Keep the existing route contract. In particular a written extra on an already nameable condition need not be minimal.

### Independent check

I enumerated b = 0 through 6. For each shared vector of b open, skip or stop settings, generate each row down to its first stop or terminal zero. Form all nonempty subsets of rows and deduplicate the resulting supports as bit sets. Delete one, then two distinct points in every possible way. Discard conditions already achievable with fewer deletions **after grouping all competitors at the previous size**. Compare the maximum x+y draw cost (sum of question counts) and the ordered vector of wanted pair costs in each group. The independent z draw adds the same costs. This avoids sampling targets and fuels but still assumes the rank model.

| Bound | Distinct supports | Minimum one, tied / total | Minimum two, tied / total | Groups with a discrepancy |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 651 | 87 / 2,009 | 344 / 4,388 | 0 |
| 5 | 2,667 | 397 / 13,037 | 2,336 / 42,396 | 0 |
| 6 | 10,795 | 1,699 / 75,521 | 13,726 / 335,728 | 0 |

A tie counts distinct supports for the same H once, irrespective of deletion order. Smaller bounds also agreed. This checks the combinatorics only.

## Counting and publication

- **D and E.** Retain the original occurrence pair and family, a packed solution and its equation. Reversal is valid. Equal counts cannot justify a later joint. Keep the logical charge on hits while comparing implementations. D’s unlimited policy saved about 49 MB allocated on the capped held-out batch, with twelve timing series lost to warm-up limits. E’s local permutation needs a map back to original slots. Its held-out residual solves fell from 17,405 to 15,551, yet a fully positive family pays setup for nothing. Use the plain worker absent advance evidence of reuse. In R distinguish an unknown pair, a proved zero and a retained positive even after eviction. Never infer a zero from a miss.
- **F.** Accept the literal split as a private option for known visible structure. Every occurrence needs a fixed mark and both sides must occur. Hidden aliases can evade this test. On visible regions S took 518 ms versus 2,320 direct and 1,529 with hints, although hints used many fewer solves and gave better intermediate widths. No held-out split succeeded. Reject automatic mixed routing on this evidence.
- **G and H.** Accept cap containment at equal total credit for the same client-first run. Releasing an extra solve to a later region while the total stays open is the crucial case excluded by G. H gives refinement and no extra payments under subdivision of one direct grant. It supplies no comparison across different grants. In S test the first changed handoff explicitly. Try stride 16 under memory pressure. The eleven-block sampled peak fell from 11.706 MB at the boundary alone to 0.467 MB at stride 16 with unchanged solves. Timing ranges overlap and forcing remains a hypothesis.
- **L and provisional K.** For two or more reachable queues, even a numeric verdict adds nothing at that look beyond intersecting the client with the queue sum. Test omission of the whole-ledger check there. Preserve previous intersections. With one open queue an extra final read can improve the display. Keep it optional and outside continuation state. K’s measured examples cost another 36–48 ms and 3.67–5.18 MB allocated despite zero extra credit. Skip it when only an already capped upper bound could improve.

## Recovery, observation and CI

- **I and J.** Accept replay against an independently trusted command history and replacement of a verified complete prefix under single ownership. The anchor cannot attest to earlier pages. Zero completed lines and a sealed restart still require the actual command boundary. Preserve the original during staging, sync and close, replace atomically, sync the directory and reopen. Refuse malformed complete lines or missing history. A model of repeated interruptions gives no filesystem durability guarantee on its own. T should state exactly which evidence survives the second interruption.
- **Provisional M.** With no initial decisions and counting the first reply and silences, accept the proposed first gap of three at 2F+3 for F ≥ 2. For F = 2 the last is at nine. The important step is the suffix argument beyond the finite window. Keep `000100011` and its inserted-silence neighbour. The last gap for F ≥ 3 remains open. Possibility supplies no replay credit.
- **CAF26.** Retain seventeen studies and four roots shares. The maximum study fell from 1,607 to 1,414 seconds, with 41 more machine minutes per run at the median. Queue overlap and smaller waits confound elapsed time. Follow the twenty-run or 1,600-second trigger and replay redistribution on the present workers first. No workflow change.

[CA39A]: https://github.com/trbarbour/cleap/blob/b0057e0d60dae1fd6d48628e93a577b268e60637/doc/reports/REPORT-CA39A.md
[CA39B]: https://github.com/trbarbour/cleap/blob/0cf38dad87e94b1f809a6d8a41fe4f3b8d9af34e/doc/reports/REPORT-CA39B.md
[CA39C]: https://github.com/trbarbour/cleap/blob/001a39dd5ad8d1d49471b3f2bc18978eba4e89f5/doc/reports/REPORT-CA39C.md
[CA39D]: https://github.com/trbarbour/cleap/blob/62fb2c5708022a3928c88f05d9acef6de26e5c52/doc/reports/REPORT-CA39D.md
[CA39E]: https://github.com/trbarbour/cleap/blob/dfe19a2da2b084b6c7e9c52b32cf4e95abd5e168/doc/reports/REPORT-CA39E.md
[CA39F]: https://github.com/trbarbour/cleap/blob/e38cfccdf7e4d3813930342747136b8339e951a3/doc/reports/REPORT-CA39F.md
[CA39G]: https://github.com/trbarbour/cleap/blob/78cf26eee2bab3d30e6d89371939783ebba03ea5/doc/reports/REPORT-CA39G.md
[CA39H]: https://github.com/trbarbour/cleap/blob/9b23710e1b1625716ac9b64d18290a63c4f84b25/doc/reports/REPORT-CA39H.md
[CA39I]: https://github.com/trbarbour/cleap/blob/99071384a4608597212d8988056f3e0c3b1f271f/doc/reports/REPORT-CA39I.md
[CA39J]: https://github.com/trbarbour/cleap/blob/d4c38189cb500dbdcab4c1525ff7f11047883901/doc/reports/REPORT-CA39J.md
[CA39K]: https://github.com/trbarbour/cleap/blob/81d81c7042d049baab641aabc936445cf5b074b8/doc/reports/REPORT-CA39K.md
[CA39L]: https://github.com/trbarbour/cleap/blob/6eb57051ccec78e2c02f5d03f805d903a091aff8/doc/reports/REPORT-CA39L.md
[CA39M]: https://github.com/trbarbour/cleap/blob/9fd475822197fdf5c9a232189cc9b588cb5b28b5/doc/reports/REPORT-CA39M.md
[CA39P]: https://github.com/trbarbour/cleap/blob/5c60c850b2966ef1be82c71368c4e63c1b7317fb/doc/reports/REPORT-CA39P.md
[CAF26]: https://github.com/trbarbour/cleap/blob/612f844ae4c4b1fc64ad39bc1f53561f97b7e1df/doc/reports/REPORT-CAF26.md
