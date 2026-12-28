# Independent Lean review after #1201

[Main through #1257](https://github.com/trbarbour/cleap/tree/c0e7d49f9158c8249a417565d5e62a1fa2ca18a7) · [Next assignments](TASK-LEAN-AFTER-1201.md) · [Handover](HANDOVER-LEAN.md)

All nineteen studies are on main. I checked reports, selected source and recorded results and independently enumerated the candidate pairs below. I did not rerun Lean, the solver or timing suites. These are recommendations for Tim. No public change or timing exception is authorised here.

## First use and the finder

[LU5](reports/REPORT-LU5.md) · [M143](reports/REPORT-M143.md) · [M144](reports/REPORT-M144.md) · [M145](reports/REPORT-M145.md) · [M146](reports/REPORT-M146.md) · [M147](reports/REPORT-M147.md)

Keep the three landed changes. #1205 handles mixed large inputs in the finder, #1234 warns at an ungrouped choice in a logic definition, and #1255 proves numeral totality before trying reduction in both request constructors. The last one fixes a failure *before* command execution. The table alone still fails on three of M147's four mixed cases. LU5's clean rehearsal reached an answer in about 3½ minutes. An independent reader remains the missing test. Offer the tutorial patch for that trial, with a working example using a fresh total constrained by equality.

### Decisions to put to Tim

1. **M143 — adopt requested sums first.** I underestimated the role of nested lets. M56 supplies rows, while M143's flattening proof handles the generated bindings. The kernel still judges the original query. Ada can work seven hours and nine is excluded. Keep exclusion scoped to the requested value. Leave unrestricted any-result expansion for a separate measurement. Preserve supplied answers, all-rules, choices and undefined-input fallback.
2. **M144 — adopt both causes and repair shared error handling.** All 209 completed replies matched and all 72 double stops retained both causes. In [NegShow](../Cleap/Bridge/NegShow.lean), `confirms` converts every kernel error to message data. Distinguish rejection, resource exhaustion and cancellation before rendering in both commands. A stopped check is undecided. Rethrow interruptions. Test the separate change to optional-stage errors explicitly. Keep the stage, cuts when known and remedy. Eight individual medians rose over 100 ms including 1,366 ms on thick:8. The final replay checked bytes only. Repeat the timing on the exact candidate.
3. **M145 — favour 1,024 bits for all three limits with a narrow, explicit tradeoff.** The trial confirms 59/77 against 57, with one further gain on 24 expensive cases. No change on the 299 client occurrences or 78 weeks. The two new hard answers avoid a large table allocation. I would accept `digits:17` going from 246 to 361 ms if reproduced on the final version. The extra search is real. Retain the other 17 slower medians in the comparison. Ask Tim for this specific exception if still needed. No general relaxation of the timing policy.
4. **M146 — read names just before recording, after settlement.** Both earlier orders preserve 435 replies and recover `digits:9`. The later of the two suffices. Disclose that a name error may now mask a reply error. This removes a late limit check, so a checked reply may appear after the nominal command budget. It saves no material work. Repeat under exclusive timing and in multi-command files before landing. The protocol changed to concurrent runs, and 121 higher medians cannot establish timing neutrality.

M143's [recorded table](../scripts/m143/summary.txt) resolves a counting ambiguity. The six published rows sum to 417. The 15 guard-based controls bring that to 432, with 79 net gains (1 + 3 + 15 + 59 + 0 + 1). Only one of 49 old fallbacks gains an answer. The strongest case is the new desk and held-out queries. The timed subset includes only two Ada questions.

M145's preservation theorem covers 1,884 of the 1,903 previous direct answers. The other 19 survived experimentally. A newly admitted fact can displace a useful one, as the five-slot control shows. Also, the nominal quarter is checked after pure work. At 10,000 heartbeats, thick:119 spent 13,052 on the fast path alone. Keep the existing limits on other resources. Measure the four changes separately and together on the current base. A wider search can hide a double stop, and moving a read can change which limit is visible.

## Evidence and edits

[M148](reports/REPORT-M148.md) · [M149](reports/REPORT-M149.md) · [M150](reports/REPORT-M150.md) · [M151](reports/REPORT-M151.md)

- **M148 and M149.** Carry actual finder evidence through the proved explanation before offering new wording. At budget 52 the necessary bound is 59. If Wednesday alone changes, its coefficient is three, so the necessary reduction is three whole hours. Feasibility after the change needs a witness. Keep the assumptions explicit and units supplied by the user. Nonzero freeN support is sufficient. Extend it to both value rows before explaining value-specific exclusions.
- **M150.** Trial internal packing with existing evidence first. Its long bakery ratios are 0.66–0.79 and exams 0.86. Explicit sparse syntax wins more on these, but dense controls cost up to 2.1 times as much and even sparse initial rows may fill up. Defer a new evidence format. Require command-level results and cold memory comparisons.
- **M151.** Use `shared` as the next experimental baseline, including eager names on strengthening streams. Measure the add-only, never-asked exception separately. The 16 recoveries include 14 with no derivation. Preserve the failed N1 and R4 results for `regain`. A client requiring replay needs a different guarantee, given 343 moments with no replay. Avoid paying 4–25% everywhere to retain proofs from the start.

## Seven fields

[REP117](reports/REPORT-REP117.md) · [REP118](reports/REPORT-REP118.md) · [REP119](reports/REPORT-REP119.md) · [REP120](reports/REPORT-REP120.md) · [REP121](reports/REPORT-REP121.md)

**The fixed-order bounds remain 6,398–6,433.** REP117 joins the seven shapes. REP118 proves the common order and restriction lemma. REP119 leaves 620 of 1,470 support placements. My proposed extra five-field checks exclude none beyond the common-field condition. Stop pursuing that filter alone. REP120 corrects 113 symmetry classes to 85. Its Lean result leaves 47 ordered three-face patterns out of 110, a different count from the exploratory 25 of 85.

### Independent cross-check

I lifted each of the 38 six-field words in REP121 §3 through all seven possible omitted ranks, recording which omissions produce each lifted word. Then I required each word to survive every omission exclusive to the other, identified exchange and simultaneous reflected reversal, and applied REP119 to their common ranks. These count ordered words modulo the stated symmetries, not support placements.

| Lengths and overlap | REP121 reproduced | Also fits REP119 |
| --- | ---: | ---: |
| 4,4,1 | 1 | 1 |
| 4,4,2 | 1 | 1 |
| 4,4,3 | 16 | 9 |
| 5,4,2 | 15 | 13 |
| 5,4,3 | 60 | 46 |
| 5,5,3 | 49 | 24 |
| 6,4,3 | 168 | 126 |
| Total | 310 | 220 |

To reproduce with [places.py](../scripts/rep121/places.py), filter its canonical pairs before calling the solver, using zero-based ranks.

```python
runs = [set(range(i, j)) for i, j in [(0, 3), (1, 5), (2, 6), (4, 7)]]
kept = {(p, q) for p, q in pairs
        if any((set(p) & set(q)) <= run for run in runs)}
```

The two singleton cases have representatives (3210, 6543) and (3210, 5432). Start there. The four-letter classification is proved, so the first three rows can proceed independently of both longer classifications. For the rest, completeness of the five- and six-letter lists is still solver evidence. The 220 are conditional. An empty solver result cannot raise the bound. Require checked coverage, valid symmetry transport and replay of every exclusion before claiming 6,399. Attack the 126-case family early to learn the cost.

## Other proof lines and integration

[REP122](reports/REPORT-REP122.md) · [REP123](reports/REPORT-REP123.md) · [REP124](reports/REPORT-REP124.md) · [REP125](reports/REPORT-REP125.md)

Use nine tests under REP122's `More` only. All 244 old residual environments are covered. Of the new 1,330 five-run one-value cases, 64 remain open under the stated search. Try to separate the two clients in `five` before generalising weights. Retain ten tests elsewhere.

REP123 handles overlap by merging constraints, including indirect conflicts. Next certify which branches fail from the text. REP124's 16 successes justify extending the private reader for nested matches. Keep the distinction between count agreement and exact naming. REP125 handles multiple call layers without arguments. Prove substitution for a shared argument before adding syntax, since two uses must share a draw.

[Integration §3.25](integration/merge-log.md) shows median ready-to-landing time down from 53 to 38.5 minutes at eight landings per hour. Keep bounded batches. Stagger certificate checks and give timings an exclusive machine. The new work needs both.
