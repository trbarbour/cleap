# Lean after #654 — bounded search and checked answers

[Inspected main at #675](https://github.com/trbarbour/cleap/tree/790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54) · [Previous review](REVIEW-LEAN-AFTER-625.md) · [Fourteen independent assignments](TASK-LEAN-AFTER-654.md)

**Start now on the inspected tree.** Put M46 (bounded divisors), M47 (reading replies), M48 (supplied proofs), M53 (mixed chains), REP35 (fresh labels) and REP38 (four fields) first. The other eight can run alongside them. Keep existing PRs and repairs with their owners. The principal obstacle to using M30 is now predictable resource use. The most useful small interface change is to let a client supply a checked derivation without choosing a finder.

## What has actually landed

Eleven studies from the Lean round are on this tree. M38 and I42 landed in #672, M42 and I41 in #679. M40, M41, M44, M45, REP31, REP32 and REP34 landed individually. I also reviewed the proposals on the following heads. These are observations at the review cut, **never dependencies**.

| Pending at inspection | Treatment |
| --- | --- |
| [M39 #688 at 4f47ca91](https://github.com/trbarbour/cleap/blob/4f47ca919fc615a9d9748190e0ee192cd3c6d937/doc/reports/REPORT-M39.md) | Provisional timing and ordering evidence |
| [M43 #687 at 06006fe2](https://github.com/trbarbour/cleap/blob/06006fe2cae00b9c55f39aec4381c64e16c5509e/doc/reports/REPORT-M43.md) | Provisional search policy and exhaustion result |
| [#686](https://github.com/trbarbour/cleap/pull/686) and [#690](https://github.com/trbarbour/cleap/pull/690) | Approved integration work. #686 subsequently merged during the review. Leave rollout with the integrator |

REP33 has no separate PR in the round inspected. **Retire the search for a counterexample to the exact three-field statement.** REP32 proves it. If work exists locally, preserve useful controls and check that the search encoded the same hypotheses. Do not wait for a negative search or start a duplicate. #653's Agda assignments remain separate.

This is a review of reports, selected declarations, scripts and data. I replayed the arithmetic described below independently. I did not run a Lean build, the benchmarks or the live integration pilot.

## From private evidence to an answer a client can use

### First bound the work

[`M30Bound.cuts`](../Cleap/Bridge/M30Bound.lean) builds candidates for **every integer** from 2 to the largest absolute coefficient of each fact. A cap on stored facts cannot bound the work to construct that list. A small input can produce a large derived row. [M45](reports/REPORT-M45.md) encountered memory exhaustion at divisor 10⁹. Independently, M39 reports 105 seconds for a failed attempt with coefficient 200,000 on a request today answers in 0.6 seconds.

Take M39 P2 and M45 P2 first. Bound candidate generation **inside** the search before allocating, across facts and rounds. Keep separate counts for generated candidates and accepted facts. Return an explicit stop with ordinary fallback. Do not call an omitted divisor evidence of impossibility. A coefficient screen at one caller is a useful interim guard only. A bounded candidate count still leaves the cost of large integer arithmetic to measure.

### Supply a proof before automating its discovery

[M38](reports/REPORT-M38.md) (#661) establishes two useful scopes. A guard contradiction rules out all results. A value contradiction also needs the equation and totality of that value. Reconstruct rows from the actual request. Keep [the library extension](../Cleap/Bridge/M38Rule.lean) separate from public support. The successful `#logic_neg_confirm` experiment was on a copy. The existing commands still recognise a particular table library.

**Recommend A for Tim's first adoption decision**, subject to compatibility checks in M48. Supplied evidence is useful independently of automation. Include the downstream exhaustive matches in M33 when costing the change. Preserve old roots and give the offending line and reason on refusal. **Defer B** until there is a bounded finder, a plan to break the M23 → M15 → ValRule dependency and a way to avoid repeated searches for the certificate, status and explanation. Give automatic rules distinct roots if introduced. No production change is assigned here.

### Order and the cost of reading

M39 changes my recommendation about M30 first. Its `first_after` compares answer tags, whereas `after_same` preserves the whole previous successful reply. Three of 41 shared positive any-result requests showed a different result with M30 first. That matters even when either witness is correct.

* Take P1 as the experimental baseline. Run today's search, try M30 only on an eligible miss **before** expensive kernel confirmation of that miss, and retain the old fallback. Keep M27 as a challenger only (P4). None of the 287 M30 stops in the 1,600-case challenge yielded an M27-only answer.
* The client median on 25 gains goes from 1.66 to 1.08 seconds. The separate 45% figure concerns 49 sampled gains. The comparison largely sums stages, with a whole-plan cross-check on clients. Ineligible overhead breached the proposed 5% threshold. Missing runs matter too. Of 351 sampled requests, 37 hit a Meta recursion limit and four exceeded 120 seconds under today's model. Do not infer real command failures on all those generated inputs or promise the simulated 0.1 seconds.
* Investigate P3 independently now. An executable reader may propose data. The kernel still has to establish every advertised claim including scope, cuts and status. A wrong or unreadable result must fail closed. No change to the [architecture](ARCHITECTURE.md), production Lean 4.36.0, L13 or D29.

## Points and exclusions fit the existing interface

[M40](reports/REPORT-M40.md) (#668) makes a useful distinction between finding a point and certifying it. Small boxes find 2,806 of 3,106 within 0.1 ms each, against 1,506 for splits. On the more distant 800, splits recover 799 against 340 with matched work. The cheaper `dive` loses 27 of 3,078 on the first cohort. **Test P1 and P2 head to head.** The proposed 200-number prefix followed by a dive is an untimed estimate. Accept P3–4. Export just numbers for checking on the original term and try straight derivations for exclusion. Investigate P5 separately because kernel replay can dominate large points.

[M41](reports/REPORT-M41.md) (#677) supplies the stronger reason to defer public split trees. Sums and lower bounds recover all ten old tree exclusions and the eleventh unsolved negative example. On ten further cases trees still win at 60 facts, and straight proofs recover them at 100. Take P1–2 for experiments. Keep 60 and 100 as comparison arms (P3), and try P4 before adding triples. Deleting an active search fact must preserve every referenced proof line. [`find_keeps`](../Cleap/Bridge/M41Pair.lean) protects previous M30 successes, without implying monotonicity under arbitrary new heuristics.

**Independent cross-check.** I filtered [M40's archive](../scripts/m40/recovered.tsv) on column eight equal to `none`. Its eleven IDs match the first eleven in [M41's archive](../scripts/m41/gained.tsv) in order. Across all 116 derivations I independently recomputed 1,199 lines with integer arithmetic. I interpreted unknowns as negative unit rows, resolved references to given or earlier rows, formed nonnegative weighted sums, checked coefficient divisibility and rounded constants upwards. Every recomputed row matched and every final row had nonnegative coefficients and positive constant. This checks the archived arithmetic. It does not check reification, reconstruct Lean proofs or turn the union of different searches and external witnesses into a complete solver.

## Projection and representation

* [M42](reports/REPORT-M42.md) (#664). [`run_of_run`](../Cleap/Bridge/M42Thin.lean) preserves successful orders with no more rows. It says nothing about elapsed time. Use simple thinning as baseline and compare pointwise domination, which cuts the sparse peak from 29 to 22. On the 45 hard requests, four complete with simple and five with pointwise. Division and combined rational redundancy reach six and fifteen respectively in exploratory scripts. Prove those transformations before counting the extra completions as Lean capabilities.
* M43's proposed order search helps on unit systems (1,261 vs 781 of 2,000), yet still completes just four of the hard 45. Exhausting supported orders cannot prove unsatisfiability. Take P1 first through a new driver using landed M44. For P2 experiment with exact canonical keys including remaining identities and limits. Do not equate two searches just because their rows have the same models. Available operations, refusal and reconstruction can differ.
* [M44](reports/REPORT-M44.md) (#657). Accept both proposals as studies. [`takeOutAny_witness`](../Cleap/Bridge/M44Scale.lean) recovers a least hidden number for a fixed visible assignment. The 30 of 33 newly covered requests admitting some row-only first step do not establish 30 full chains. Stop at a residual congruence. A sequence of local minima need not give an order-independent canonical tuple. Divide by a positive common divisor and round signed constants exactly.
* [M45](reports/REPORT-M45.md) (#662). Lazy search visited 1,794 of 17,082 cases on positive systems, about 10.5%. For exclusions [`check_iff`](../Cleap/Bridge/M45Lazy.lean) demands complete ordered coverage. Equal list lengths can hide a duplicate and a gap. Try P1 on the 1,006 of 1,514 systems sharing multipliers. Prove a uniform positive lower bound for the combined constant. Shared syntax alone cannot license reuse. Keep explicit coverage when the bound fails.

## Which observations are justified?

**[REP31](reports/REPORT-REP31.md) (#660).** Use `Within` for the finite fragment. [`count_ways`](../Cleap/Bridge/REP31Source.lean) relates source multiplicity to shares at positive fuel given freshness, a settled result and no budget cut. Six generated examples have translation proofs. There is no general generator theorem. Remove freshness and budget obligations constructively on separate fronts before considering automatic emission. A constructor with arguments requires a richer account of the world. An unchosen branch must not silently multiply a count. Never add the shares of repeated rounds.

**[REP32](reports/REPORT-REP32.md) (#659).** Accept the proof. My earlier concern about conditioning is resolved by [`pace_fix`](../Cleap/Bridge/REP32Fields.lean). Fix the decision itself even when a reordered demand makes it earlier. Fixing a prefix of the tape would be invalid. Finite positive weights then let zero extra average cost imply zero on each run. Use 23 tests for proofs of agreement for a shared bit result and three shared fields in the same environment. Least means among subsets of REP29's 26. Keep the existing 26-test executable procedure. For four fields the filter removes four single-follow-up tests with no prior field and twelve with one prior field, leaving 92 of 108. Their necessity is open.

**[REP34](reports/REPORT-REP34.md) (#675).** Keep [`Five.assemble`](../Cleap/Bridge/REP34Assemble.lean) and defer a command. Seven handwritten items remain, but the tested median is 2.47 seconds against 4.54 with the full producer. Rollback at four boundaries and successful retry are valuable. A matching text record checks consistency and cannot certify who produced it. Revisit on a second real client family or a wider source language.

## Integration while the work runs

The #690 proposal records ten green first attempts covering 30 changes, 134 queue minutes against 389 estimated serially. That supports continuing batching. It does not measure an arbitrary new mix of Lean changes. Use the [rules on current main](CHECKS.md) as each change lands. #690 removes the trial count, with the two-list implementation still separate.

* [I41](reports/REPORT-I41.md) (#670) supports the approved narrow extension for `Audit/InventoryExamples.lean` and `Cleap/Bridge/AuditAllImports.lean` only. All 24 orders agreed. A module and entry can disappear together and leave a clean inventory. Require independent exact content, mode and deletion checks against individually integrated heads, no extra paths, unique line ownership, stable generator, repeat generation and combined CI. Rebuild each subdivision on its actual base. Keep generator and audit-policy edits alone.
* [I42](reports/REPORT-I42.md) (#663). Support the approved step timeouts in #686 first. Separate timeout, refusal, validation failure and fallback in the record. Measure lost good transfers and time to verdict before considering a replacement downloader. Leave I38 and all live changes with existing owners.

Let local proof work proceed while CI drains. Coordinate benchmark slots across hosts, release completed work according to review and queue capacity, and refresh only the selected landing. No change here authorises a new exception.
