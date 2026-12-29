# Independent Lean review after #1379

29 December 2026 · [Main through #1437](https://github.com/trbarbour/cleap/tree/792233c37b65f754441c27bf58c994f6867b4e09) · [Next assignments](TASK-LEAN-AFTER-1379.md) · [Handover](HANDOVER-LEAN.md)

All 21 briefs have reports. This review also covers REP151B, the three landed command changes and the separate M176A candidate. I inspected selected source and recorded results and ran two independent implementations of the six-field search. I did not rebuild Lean or repeat command timings. No public change or timing waiver is granted here.

## The next lower bound looks within reach

[REP147](reports/REPORT-REP147.md) · [REP148](reports/REPORT-REP148.md) · [REP149](reports/REPORT-REP149.md) · [REP150](reports/REPORT-REP150.md) · [REP151](reports/REPORT-REP151.md) · [REP151B](reports/REPORT-REP151B.md) · [REP152](reports/REPORT-REP152.md) · [REP153](reports/REPORT-REP153.md)

**The proved interval remains 6,399–6,427 fixed orders.** REP147 establishes the three length exclusions and REP148 checks the earlier 13,269 count. REP150 and REP151 remove the short-word case. REP152 and REP151B go further, with REP151B excluding all three-long-word cases without relying on the full length reduction. Stop searching those families.

I checked [the statement of next_bound](../Cleap/Tests/REP151BNone.lean). What remains is an empty surplus word and two absent words. The absent words either share exactly the same three fields, or have five fields each with three in common. **Both cases have three common fields.** Their six-field faces already carry much more information than a general six-field search assumes.

The [projection note and executable replay](NOTE-LEAN-1379-FACES.md) give the reduction. The twelve compatible arrangements from REP111 determine every three-letter support except the shared one. In the short case the missing words must be reverses, and one six-field search suffices. In the long case choose which outside field to omit and which direction to read. These choices reduce the work to 106 representatives. My first search found no completion for any of 12 short or 360 long signatures. A second Python implementation regenerated the coverage sets, accepted the positive control and excluded all 107 chosen representatives.

**Prioritise checked coverage and replay.** These computations do not establish the Lean theorem. REP149's estimate of two kernel hours concerns 1,070 unrestricted starts. Try the restricted cases before investing in that general classification. On the upper side, REP153 recovered 1,988 twice, including a list differing by one tail. Keep the tight starts fixed and try exact improvement on a selected region. More seeds of the same winning start have little evidence in their favour.

## What changed for users

[LU8](reports/REPORT-LU8.md) · [M170](reports/REPORT-M170.md) · [M170A](reports/REPORT-M170A.md) · [M171](reports/REPORT-M171.md) · [M171A](reports/REPORT-M171A.md) · [M174](reports/REPORT-M174.md) · [M178](reports/REPORT-M178.md) · [M178A](reports/REPORT-M178A.md)

- **NixOS.** [Getting started](GETTING-STARTED.md) now gives a tested shell. LU8 ran 35 steps and checked 78 replies in an emulated NixOS 26.11 guest. The first attempt stalled and the successful run used a new disk. The [offline checklist](../scripts/lu8/OFFLINE.md) keeps the Nixpkgs source as well as the tools. The [repair exercise](../scripts/lu8/REPAIRS.md) is a good first test. An exact nearest repair has no implication that every larger change works. A human first run is still missing.
- **#1435.** Keep the common coefficient reader for requested values and the per-row division before search. It implements exact integer bound tightening with checked evidence. M170A's direct count rose from 388 to 654 on 743 value cases and from 99 to 108 on 134 division cases. The earlier nine costly misses are explained by divisors above the sequential trial budget. Six changed explanations still need their original guard positions preserved in regression tests.
- **#1436.** Keep the opt-in repair on named sums. The 1,796 directional answers agreed with enumeration. A match outside the reader's scope must still disable advice for the entire query. Preserve the plain answer if additional work stops.
- **#1437.** The [four recorded groups](../scripts/m178a/summary.txt) sum to 47 → 66 answers on 74 requests, 71.7 → 14.8 s. Retain the two open-case slowdowns, halts(6) and stops(6), about 326 and 112 ms. A witness on one branch suffices, whereas a global negative needs all branches checked. The [current dispatcher](../Cleap/Bridge/NegFind.lean) enters the requested-value path before alternative discovery. Thus M170A's earlier ability to ask a displayed number back now has a new gap on choices. Close it first. Then extend named repairs to alternatives. Neither step should silently turn an open branch into an exclusion.

## Open confirmation PR

[M176](reports/REPORT-M176.md) · [#1438](https://github.com/trbarbour/cleap/pull/1438) · [M176A at reviewed head](https://github.com/trbarbour/cleap/blob/450c3a06e427a69c82ae87886427c4ed71908ca8/doc/reports/REPORT-M176A.md)

Tim chose direct reading of written evidence. I support the design and keeping the original notation. The reader constructs evidence for the existing kernel check and hands unsupported syntax back to Lean in full. Four long bakeries take 25–33% of the earlier time. Five previously stopped cases now complete. Keep the one changed limit quotation explicit.

**Retain the failed fourth timing condition.** The three fallback medians rose by 255, 234 and 631 ms. Aggregate fallback time was 0.996 of baseline, but 100 days was also slower by 884 and 650 ms in two of three repeats. The small instruction-count differences support low extra work. They do not establish that all elapsed differences are noise. The printed 54.0 versus 53.8 billion instructions gives about 0.37% from rounded figures, and 91 days was not counted. Ask the existing owner to report unrounded counts and an alternating, paired fallback comparison. Keep any repeatable exception separate for Tim. No independent branch should change this command while #1438 is open. Test editor information and term identity separately from the logical soundness of acceptance.

## Other proposals

[M172](reports/REPORT-M172.md) · [M173](reports/REPORT-M173.md) · [M175](reports/REPORT-M175.md) · [M177](reports/REPORT-M177.md)

- **M173.** Retire the longer elimination chain as a candidate. It recovered 21,006 of 21,008 targeted M53 misses. One sum from M30 found all 21,008 and the bounded finder already had them. These are no new public answers. Use quick look plus one sum for refutation experiments, explicitly retaining the 148 integer-only losses. Where preservation matters, quick look plus both keeps those but missed the held-out ceiling at 1.11 against 1.10. Test quick look before the actual finder, returning a checked point when successful. The 0.55 ratio is against M30 in the study.
- **M175.** Reject easy-first as a replacement. It loses front:295. Defer automatic retry. Rebase the trial on #1435's divided rows and measure only additional settled answers after fallback. The reported 170 of 239 concern an earlier search. A direct-search theorem alone cannot reserve time for the table.
- **M172.** Favour a private conditional repair on current named sums. All six desks have working pairs. Of 510 trials, 292 have a nearest second change, 28 need only the first and 190 cannot be repaired with that second input. Require an explicit first value. Do not minimise incomparable units or infer a globally best pair.
- **M177.** Trial an opt-in explanation on table replies before proposing public wording. Of 1,046 evidenced answers, 282 became checked trees. The independent enumeration is exhaustive for 249 of those and bounded for 33. A half-line must be supported in every leaf. Keep evidence using exact integer bound tightening separate. A split-only multiplier explanation cannot generally express it.

## Other proof work

[REP154](reports/REPORT-REP154.md) · [REP155](reports/REPORT-REP155.md) · [REP156](reports/REPORT-REP156.md) · [REP157](reports/REPORT-REP157.md)

REP154 closes 85 fractional-weight cases and REP155 closes 65 more. This leaves **93 of 7,014** environments outside the sufficient conditions. Prioritise the 78 where only one piece ends at the start. Keep ten tests outside proved coverage. REP156 proves agreement for seven pair programs. Automate reading and proof construction before widening the language. REP157 establishes fuel-indexed recursion for a restricted shape. Start with one changing argument and keep cut distinct from failure. Unknown naturals do not automatically provide a finite counting world.

[Integration §3.28](integration/merge-log.md) reports a median ready-to-landing wait of 41 minutes and a maximum of 103. Preserve bounded batching. Sequence memory-heavy certificate checks and reserve quiet timing slots.
