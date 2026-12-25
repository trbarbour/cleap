# Lean after #562 — remove unused packing first

25 December 2026 · [Inspected main](https://github.com/trbarbour/cleap/tree/d99d0331be06b63dde9e9b9e9cc046488e780a86) · [Previous review](REVIEW-LEAN-AFTER-554.md) · [Work for Claude](TASK-LEAN-AFTER-562.md)

**Adopt I37's optimisation in stages, subject to an independent comparison of the actual replacement build.** Start that comparison now. Keep every check and the present publication path until it passes. Prioritise this over verdict reuse and live batching. In parallel start M30 and REP26. No pending PR is needed.

This review covers visible Lean work through #583 plus #585 and #587. I read the reports and selected implementations, replayed the recorded CI timing model, ran its 15 Python tests and checked the E manifest. I did not rebuild Lean or reproduce the Lake packing benchmark. Open results below are linked to the revisions inspected. A local assignment with no PR might be complete. Check ownership before dispatch.

## I37 — what the evidence buys

[Report](reports/REPORT-I37.md) · [Timing model](../scripts/i37/landing_path.py) · [Live set trial](../scripts/i37/live_set.py) · [Pruner](../scripts/prune-lake-cache.py)

The build needs a list of live cache inputs. On this toolchain, asking Lake to record outputs with `-o` also packs module archives. The pruner discards the archives and keeps the separate files named by the records. Avoiding this work leaves the mathematical checks intact. It is particularly attractive because the build precedes all four groups of Lean self-tests. Speeding up an individual group can simply move the bottleneck to another group.

I reproduced the 134 usable landings (two reruns excluded), including 56 Lean-only and 10 mixed. With the current four-group layout and at most 40 changed modules compiled, 22 Lean-only runs had median checks of **490 seconds**. In seven with no compilation the build step took a median 84 seconds. The 5-second comparison is a check job replaying a build. Its environment differs. The reported local alternating trials provide additional support for the mechanism.

I varied the assumption behind the headline saving. Use `read(DATA)` and the warm selection in `report`, then compute the paired difference `run.length() - faster_replay(run, cap).length()` on each run. For mixed runs include all ten. The model holds runner waits fixed.

| Cap on build time outside recorded compilation | Warm Lean median saved (range), seconds | Mixed median saved |
| ---: | ---: | ---: |
| 5 s | 72 (50–97) | 0 s |
| 12 s | 65 (43–90) | 0 s |
| 20 s | 57 (35–82) | 0 s |
| 40 s | 37 (15–62) | 0 s |

Thus 72 seconds is a **modelled** reduction of about 15% of warm Lean check time. The non-compiling segment includes work besides packing. Compilation and packing may also overlap. Measure total build plus pruning and downstream replay, including early-store replacement. Do not extrapolate to all PRs, runner minutes or queue throughput. Retain coverage, audit, inventory and all self-tests. A zero median critical-path saving from removing a check says nothing about its value.

### One missing comparison before switching

In `live_set.main` the trial obtains `packed` and `traced` **after the same build with output recording enabled**. Both copies pruned for comparison come from that store. Later builds without the option are timed, but their traces are not used for that equality test. The 1,146 matching keys and 4,240 matching retained paths are strong evidence for the reader on one tree. They leave open whether a real replacement build produces all the same usable outputs. The path comparison alone also misses changed content. The timing harness uses hard links, so an in-place write could affect another arm.

* Compare independently populated stores with and without recording on the same inputs. Include fresh compilation, full hits, partial misses, removals and early-build replacement. Compare keys, output kinds and actual retained contents. Demand successful replay in a clean consumer with compilation forbidden. Detect stale extra entries too.
* Use an explicit module versus single-file representation. The trial's `none.ltar` satisfies the pruner's suffix test without proving agreement on module outputs. Keep version, scope, shape, duplicate, ownership and postcondition checks. Validate before deleting anything. A missing trace is especially hard to detect by walking the remaining files alone.
* First compare beside the authoritative path. Then canary the genuine replacement with a clean fallback and explicit rollback. Measure both ordinary and shadow builds. Leave weekly full audit alone. On ambiguous input publish no suspect store. Do not treat a downstream compile refusal as the normal way to validate the producer.

The [I38 brief](TASK-LEAN-AFTER-562.md#i38) specifies the evidence for a separate change. No live CI or cache change is made here.

## Integration decisions

[The I35 rehearsal](reports/REPORT-I35-REHEARSAL.md) justified the stricter settings that Tim has already enabled. The old settings allowed the stale landing in three sequential trials. With both protections on, none of 221 races produced it. Preserve one writer and the post-merge check. The experiment gives no universal atomicity guarantee. Documentation still has short checks but must be current too. The coordinator instructions now reflect [CHECKS rule 5](CHECKS.md).

[I36](reports/REPORT-I36.md) merits a **revised baseline before a live pilot**. At 2% failures the 73-change replay estimates a fall from 231 to 79 minutes median wait. This includes a particular mixed workload. The same-stream proposal retains much of that gain, yet 17 of 21 otherwise eligible Lean changes touch the same generated inventory. A Lean-only queue gets limited benefit. The model did not compile the proposed shared-list combinations. Keep them excluded until deterministic regeneration and a real combined build are demonstrated.

[The pilot proposal #587](https://github.com/trbarbour/cleap/blob/ff8f0fe0f66d924ccacb89cf12fcadb0b0900146/scripts/batch_pilot.py) records Tim's approval for up to ten same-stream batches of at most four. Proceed under that separate authorisation once the implementation passes its own review and checks. Keep the live I37 change outside the measurement window or restart the baseline on each side of the switch. Offline validation can run now. Keep all individual checks. Replay the proposed two-consecutive-worse-medians stop rule, which has not been tested. A median can conceal one very late member. Track oldest-member delay and the existing service targets alongside it. Retain immediate safety stops, two red batches in ten and the three-minute extra-member bound. Treat the serial comparison as an estimate. Reconcile each Batch-of entry against the reviewed head, ancestry and landing before assigning credit. No changes to the queue in this round.

[I32](reports/REPORT-I32.md) and [corrected I28](reports/REPORT-I28.md) support using project options for representative timings and checking them in the probe. Keep intentional alternate settings explicit. The 64-call old proof correction from 94 to 62 seconds matters for comparisons. The conclusion on recursive table proofs stands. Revisit older timings only if they determine a decision. The more actionable issue is C3 in [the registration test](../scripts/checks.d/060-E5-registration.sh). The unmodified copy already fails. The named diagnostic still distinguishes the mutation, so the test retains some force. Get a clean positive control for C3 and C3b before relying on exit status. [I33](reports/REPORT-I33.md) has been adopted in #569. Reachability cannot detect a weak negative control.

## Arithmetic — a solved benchmark and an open design question

[M26](reports/REPORT-M26.md) closes the E sample. I joined the E rows labelled `any` in [M17](../scripts/m17/outcomes.tsv) against [joined.tsv](../scripts/m26/joined.tsv) by system and request. All 562 keys occur once, with no missing inputs. Assign each exclusion to the first applicable category below to avoid double counting.

| Category | Requests |
| --- | ---: |
| Positive answer | 110 |
| M23 | 418 |
| M24 beyond M23 | 8 |
| M25 beyond the preceding methods | 22 |
| M26 hand derivations | 4 |

Five of the 22 box cases also have M27 evidence. The final four already fit M23's proof language. Search is the gap there. [M26Answer](../Cleap/Bridge/M26Answer.lean) connects row satisfiability to a result for the stated grammar. The manifest is an external accounting of several kinds of evidence. Keep that distinct from a single Lean theorem quantifying over the sample, and from completeness on arbitrary programs.

[M27 P1–P4](reports/REPORT-M27.md) — prefer the combined finder at 500 if elimination is adopted. At 200 it finds 400 versus 403 sums and loses E:1422 relative to the old order with scanning. Use 200 only under an explicit cost policy. Stop tuning sums on E. [scan_final](../Cleap/Bridge/M27Both.lean) justifies a negative statement about the checked multiplier family on a completed miss under its hypotheses. A stopped search has no such conclusion. Neither establishes a solution. Preserve these distinctions in diagnostics.

[M28 #581](https://github.com/trbarbour/cleap/blob/8db59f9f4ac966e344ad39efd81b9bf3a75c2e75/doc/reports/REPORT-M28.md) — promising for repeated requests. Recompute the constants of one rule graph. `reachOf_complete` characterises successful reuse of that graph given an initial successful replay. Its complement can contain other exclusions. Even values in the odd-result example show why interval interpolation is unsound. The 852 recorded cases without holes do not supersede the example. Try a bounded, query-specific cache only after checking premises and measuring break-even including period construction. A product of divisors may greatly exceed the useful period. Defer parameterised search and any default table change.

## Representation and validation

* [REP20](reports/REPORT-REP20.md) resolves the four-query mixing concern for the indexed interface. Keep the common term and the evidence for each query. Agreement by identities can justify replacement without proving which text the generator read. A constructor-only client distinguishes programs identified by the four. [REP17](reports/REPORT-REP17.md) supplies a fifth observation under additional premises. Prove a combined interface before designing a command.
* [REP21 #578](https://github.com/trbarbour/cleap/blob/df53c212c9760007ce01f4f303e5701e1c500248/doc/reports/REPORT-REP21.md) — accept the fixed-environment result within C6 subject to integration. The three observations for a bit result suffice even for repeated calls. General result types use joint tests with the shared bit. Equality of the two induced equivalence relations does not make sharing interchangeable with re-evaluation for a single program. Keep shared decisions and private calls distinct.
* [REP22 #583](https://github.com/trbarbour/cleap/blob/ee07dda4013f0041c76723803c60c36883facb7b/doc/reports/REPORT-REP22.md) — the valid twin maps and matching log atoms in `dropped_twin` justify the narrow dropping claim. Flipping aliases preserves the stated round counts and cuts. A point at 8 versus 17 calls can still change witnessed status and apparent exhaustiveness. Do not canonicalise logs or hide budgets on this evidence. REP25 owns the separate bijective renaming question.
* [REP23 #585](https://github.com/trbarbour/cleap/blob/2d6e65807fa5b0569b7ee1915200d4b44f2c771c/doc/reports/REPORT-REP23.md) — use the existing source semantics. Two visible field tests separate the joint relation. Keep `Whole` on the stronger client theorem. A pair whose first field succeeds and whose second fails can be distinguished from outright failure by a lazy first projection, although both complete relations are empty. For partial clients, investigate ordered partial observations before claiming the total relation suffices. Preserve separate interfaces for private evidence and multiplicity.
* [V35](reports/REPORT-V35.md) — accept the recommendation to leave production unchanged. Reduced transparency can withhold valid evidence. The finite matrix found no wrong acceptance. One local adjustment does not cover the other reads or named types. Preserve the fail-closed behaviour and revisit only for a concrete client.

Keep the [architecture's separation of observations](ARCHITECTURE.md#solutions-witnesses-derivations-and-observations). A successful witness, an exclusion for a value, the reach of a fixed certificate and the operational end of a search are four different things a client might ask about. The implementation should expose the evidence appropriate to each.
