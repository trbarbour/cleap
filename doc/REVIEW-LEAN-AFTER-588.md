# Lean after #588 — what the new proofs justify

25 December 2026 · [Inspected main](https://github.com/trbarbour/cleap/tree/e246aad5c507151036597e348246ab60e8d795b5) · [Previous review](REVIEW-LEAN-AFTER-562.md) · [Dispatch and briefs](TASK-LEAN-AFTER-588.md)

**Start M33, M34 and REP28 in spare slots.** M33 is the time-sensitive comparison. The other two are proof work. Five further tasks use only this same landed revision. Keep the integration and check changes with their current owners. No need to wait for a short queue.

**I recommend adopting I38's staged rollout after the batching measurement window.** I38 closes the main experimental gap in I37. Leave the solver defaults, public commands and cache policy unchanged for now. Tim decides production adoption. This review changes documentation only.

## Status and evidence

On the inspected tree all eight #588 topics have reports available across main and open PRs. M30 and I38 landed together in [#606](https://github.com/trbarbour/cleap/pull/606). M31, M32, REP26 and REP27 have landed individually, as have the earlier M29, REP24 and REP25. I40 and the I36 supplement ([#623](https://github.com/trbarbour/cleap/pull/623)), I39 ([#624](https://github.com/trbarbour/cleap/pull/624)) and the download retry ([#617](https://github.com/trbarbour/cleap/pull/617)) were open. Treat their results as provisional. The approved batch trial is running. Four aggregate PRs had merged at inspection (#604, #606, #620 and #622). That count alone says nothing about comparative throughput.

I checked selected Lean declarations and implementation paths, compared the recorded data, and ran the offline tests below. I did not recompile Lean, run the full Lake comparison or change any workflow. Keep Lean 4.36.0, L13, D29 and the existing stricter local proof profiles.

## Arithmetic — separate finding evidence from checking it

### M31 closes the sample

[REPORT-M31](reports/REPORT-M31.md) and [M31Table](../Cleap/Bridge/M31Table.lean) replace the script-only join with eight checked parts joined by `run_append`. The important result is `setE_decided`. For each **listed** request it connects membership to a total source derivation or exclusion. The pinned profile uses at most `propext` and `Quot.sound`. Use `yes_iff` and the checked table pattern for results other proofs consume. Keep the generated table outside ordinary client imports.

I extracted the ordered places and the first evidence constructor on each table line. They match all 562 distinct E/any requests in [M17](../scripts/m17/outcomes.tsv) in order. I joined them to [M26](../scripts/m26/joined.tsv) and [M30](../scripts/m30/found.tsv) by system and request. Neither file labels a positive M31 key excluded or vice versa.

| M31 primary evidence | Count | What the independent M30 finder returned |
| --- | ---: | --- |
| Point | 110 | 83 points, 27 stops |
| Sum | 405 | 405 exclusions |
| Box | 17 | 17 exclusions |
| Rounded derivation | 30 | 30 exclusions |

The primary evidence classes depend on which proof the table keeps first. They do not imply uniqueness or necessity of that proof method. The theorem uses its own seed-17 reconstruction and the supplied list. Agreement of the draw with StdGen is tested, and the historical criterion selecting those places is external. This does not decide the other 9,438 E systems.

### M30 and M29

[REPORT-M30](reports/REPORT-M30.md) P1 and P3 are right. Compare M30 with M27 and stop tuning on E. M30 finds a checked derivation for all 452 negative cases without a new proof language. It does not decide every request. The 27 stops above are a useful warning against reading “no new fact” as infeasibility. On the wider sample 1,140 of 22,093 stopped. The classification of three of those as infeasible comes from the external comparison. The Lean counterexample independently establishes incompleteness. The 1,503 recorded kernel replays and the wider script checks are different evidence.

Keep the three-way reply of [M30Bound](../Cleap/Bridge/M30Bound.lean). A point establishes a source result under the grammar premise of `seek_result`. A checked exclusion and a stop have different meanings. For P2 try a single certified integer split with a bounded tree size. Both children must exclude, one checked point may suffice, and an unresolved child generally prevents exclusion. In the reported stalled example 3a + 4b ≥ 8, 3a + 2b ≤ 7 and 3b + 2 ≤ 5a, split at b ≤ 1 versus b ≥ 2. In the first child subtraction forces b ≥ 1, hence b = 1 and 4 ≤ 3a ≤ 5. In the second, 8 ≤ 5a and 3a ≤ 3. Both are impossible over naturals. This gives M34 a concrete first proof obligation, not a general termination argument.

[REPORT-M29](reports/REPORT-M29.md) P1 is ready for a compositional proof. `project_iff` eliminates one coordinate exactly when splitting succeeds. Recheck the coefficient condition after every step. Reconstruct witnesses in reverse order. It is possible to certify a finite visible relation despite unbounded private choices. None of the 45 difficult cases became bounded by one elimination, so keep this a semantic operation until a client demonstrates benefit. P2 deserves an independent residue experiment. From x ≤ 2t ≤ y one needs an even number in the interval. Pairwise comparison x ≤ y alone admits x = y = 1.

### M32

Accept [M32's recommendation](reports/REPORT-M32.md) against a compiled search cache. `licensed` and `answers_excl` justify hits. They do not erase the cost of looking up an alternating workload. For many related kernel queries prefer a theorem about the request. Treat period eight as a test setting. For A:13958 the useful period was 20 versus a divisor product of 600, yet its set covered only one value. A checked single remainder could amortise cost without constructing every class. A value outside that class carries no positive information. Keep the computed period checked even if the heuristic happens to find a minimum throughout the sample.

## Representation — ask which observations survive

[REP24](reports/REPORT-REP24.md) gives a Lean counterpart to [CA15B](reports/REPORT-CA15B.md). At a fixed level, a successful partial decision map represents all compatible completions of unread choices. For a declared finite choice-only world, a good program, no budget cut and a valid reader, `searchAt_count` weights occurrences by the product of unread arities. A lazy conjunction has four assignments, three occurrences and two distinct Boolean values. Counting answers alone recovers neither of the other counts in general. A repeated alternative can return the same value while its recorded decision keeps the regions disjoint. Guards can remove completions. An infinite numeric domain has no such finite product. Keep the world, level and completeness premises explicit. Do not sum repeated rounds.

[REP25](reports/REPORT-REP25.md) resolves the earlier question about finite credit more strongly than expected. In [leafLabel_ren](../Cleap/Bridge/REP25Label.lean) the renamed context and branch give the same ordered solver input, so the theorem works for any solver at the same credit. This explains why REP19's guard-order example is consistent with the result. A bijection changes names while preserving column order. Sorting by the new names can change that order. Keep the result as a transport theorem. Sharing a cache entry would also need inverse transport of named outputs, freshness, visible roots and a specified client.

[REP26](reports/REPORT-REP26.md) gives the right boundary for the five-observer theorem. Use `Shown.iff_clients` as the behavioural interface and `Five` as one way to supply evidence. The constructor test needs its own exposure and place coverage. Each complete round needs its own completeness premise. A correct behavioural index still cannot identify the text that generated it. Prototype provenance checks privately before adding a command. The theorem does not cover arbitrary generated clients or compared terms with the extra constructor observer inside.

[REP27](reports/REPORT-REP27.md) establishes eight sufficient and individually necessary tests for a shared bit result beside a fixed pair environment. The reason one field after the result suffices is that a field has already been learned or the environment has not been entered. The three-field counterexample blocks that shortcut in general. Investigate the next depth and repeated calls separately. Keep the distinction between a client equivalence and an operational rewrite from sharing to repeated execution.

These results support [the architecture](ARCHITECTURE.md#solutions-witnesses-derivations-and-observations). Use joint relations for total visible refinements, partial observations for lazy clients, weighted regions for model counts and ordered traces for bounded search. No one of these justifies replacing all the others.

## Integration and checks

### I38 — ready for staged adoption

[REPORT-I38](reports/REPORT-I38.md) compares genuine independent builds with and without output recording. Both cold builds yielded 1,168 records and 3,160 retained files agreeing by content. The compressed archives differed. Compare extracted records and bytes, and do not require identical archive metadata. The reported paired local savings were 62.6 seconds on full hits and 60.7 seconds with 23 targets rebuilt. These are three pairs per warm case on one library revision. They support the mechanism behind I37, without establishing a hosted saving.

I ran all nine `Reader` tests in [test_i38.py](../scripts/i38/test_i38.py). The [reader](../scripts/i38/live_set.py) checks formats, target kinds, trace pairing, inconsistent duplicate keys and actual record outputs. A missing trace together with its output can escape directory inspection. A clean consumer is therefore a condition of adoption.

1. After the batching window, keep the old producer authoritative and compare both ordinary and early builds. Require ten matching Lean landings including three early builds. Log the exact revision, mode and any discrepancy. Investigate mismatches even if the old producer passes.
2. Then switch by explicit input on a canary. Require a fresh, isolated `lake build --no-build --wfail` from the pruned store before publication. Keep the loading audits. A no-build check alone cannot detect wrong bytes under the expected name. Fail on refusal, use a separate clean run to revert, and keep the weekly full audit unchanged.
3. Require five ordinary and five early successes, no unexplained disagreement and at least 40 seconds median build-step saving. Also report net time including the new consumer. Revalidate on toolchain changes. Do not silently treat unsupported trace kinds as empty.

### Open proposals

* [I39](https://github.com/trbarbour/cleap/blob/fa8cf82fd6a2c09606d01341f2fdc4ec5c852ed4/doc/reports/REPORT-I39.md) — support the approved repair after checks. The new control imports fixtures and must succeed. Each mutation must fail with the intended single diagnostic. This catches a checker that logs a fault but exits successfully. Leave C3b sensitive to an import becoming redundant. If that happens, pick another actual dependency.
* [I40](https://github.com/trbarbour/cleap/blob/6230c7c4a2dfbaef1632d29b962e99bc4d66e1f7/doc/reports/REPORT-I40.md) — I ran all 12 tests and replayed the recorded grouping model. With shorter registration, moving only 141 from b to c yields a modelled median 20 seconds (14–25) on 15 later Lean-only runs, or 17 with the slower registration assumption. Accept the single move already in #624. Leave 064 and 151 alone. The reported zero regressions are within these draws. Review the next measurements before assigning more work by group.
* [I36 supplement](https://github.com/trbarbour/cleap/blob/6230c7c4a2dfbaef1632d29b962e99bc4d66e1f7/doc/reports/REPORT-I36.md), §5.1 — retain the cumulative queue-time rule already in the pilot, including costs of returned changes. Two slower member medians can occur even as the queue drains faster. At three minutes per extra member and 2% failures the replay ends 89% of sound pilots by the former test versus 18% by queue time alone. This was selected on the replay sample. Keep the oldest-member delay visible and all safety stops. Do not extend the pilot from these simulations alone.
* [#617](https://github.com/trbarbour/cleap/blob/8070f4eae3883640cea872cc272a61979898da38/scripts/patient-downloads.sh) — support bounded retries for transient installer failures. The settings apply to later curl calls in the job too. Audit those callers and prefer limiting the setting to installation where practical. Retain the local controls for a permanent refusal and interrupted output. Add a transient response carrying a nonempty error body and assert the consumer receives exactly the successful body once. Do not broaden retries to arbitrary errors or soften a failed check.

No production work is authorised by this review. Keep pilot decisions and live CI changes with Tim and the integrator.
