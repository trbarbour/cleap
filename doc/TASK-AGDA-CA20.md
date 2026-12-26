# CA20 and CAF8 — from solver results to executable clients

[Review](REVIEW-AGDA-AFTER-653.md) · [Stream](STREAMS.md#agda-after-ca19)

## Dispatch

**All fourteen investigations can begin locally.** Claude chooses concurrency. Prefer A, B, F, G, H, I and J and schedule CAF8 when a host is free. Other studies may proceed at the same time. Check local ownership before starting. One owner per code, separate worktrees and build directories. For each use the identical [landed tree](https://github.com/trbarbour/cleap/tree/790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54) at `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Read the brief separately. No sibling or pending branch supplies a lemma, expected table, generated file or benchmark baseline.

Keep work private under the paths below, except for the two explicit repair scopes in G and H. Leave shared APIs, the generator, pin, selectors, CI, Lean and coordination files unchanged. No other task edits G or H's targets. Stage repairs locally against the same original tree. **Land G and H individually**, after the coordinator checks clients and their historical controls. If a later study imports a repaired definition, repeat its checks on selection and distinguish original from repaired measurements. No task may require a repair to be correct or even landed. If a repair needs edits outside its scope, keep the prototype private and report exactly which consumers need migration.

Stagger full checks and reserve exclusive timing slots across streams. Slow starts if reviews, fixes or memory become limiting. One coordinator selects ready changes under the [current integration rules](../CLAUDE.md#pull-request-integration). Respect [CHECKS](CHECKS.md) on the selected base. No dependency on #690, manual grouping or holding work for companions. Refresh only selected work. Inspect changed dependencies and rerun against the integration base before landing. Keep historical measurements pinned to their source revision.

## Common acceptance

* For CA20A own only `agda/clients/CA20A/`, `agda/test/refused/CA20A/`, `agda/ca20a/`, `agda/caf3/inventory/CA20A.tsv`, `doc/reports/REPORT-CA20A.md` and `doc/trace/CA20A.md`. Substitute the code throughout. CAF8 owns only `agda/caf8/`, its report and trace. Use private modules and drivers. Keep mutations and generated build products in disposable copies.
* Follow the [two-class audit](ARCHITECTURE.md#agda-audit-classes-and-strictness). Checked Agda uses `{-# OPTIONS --safe --cubical-compatible #-}` and fatal warnings. No holes, postulates, unchecked recursion, full or erased clients or support imports into core. Strict stays in declared measurement support. Review each proposed inventory role and reason from `python3 agda/caf3/gate.py propose`. Run `agda/caf2/run.sh roots` for each new core root relative to agda.
* Check discovery, diagnostics and passing twins. Include `-- expect:` and explain each refusal. Run focused tests first, then all eight parts on clean tracked sources with `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh` before handoff. Check the trace. Document manual tests separately.
* State the quantified contract, actual landed definitions used, smallest separating example, commands, evidence, limitations and recommendation. Supply executable negative controls. A checked counterexample and strongest corrected result are useful. A parallel model without a bridge does not settle a claim about an existing reader or solver.
* For measurements verify outputs first, use matched forcing and inputs, fresh runs, interleaved variants and warm-up. Publish raw data, medians, spread, memory method, timeouts and build flags. Aim for seven timed rounds for small clients. CAF8 specifies its own expensive trials. Keep instrumentation separate and performance thresholds out of CI.


## CA20A

**Compose the fast payment outcome.** Use CA19G's indexed walk with ranges off and CA19H's status rule. Project answers from the walk before any generic settlement. Prove ordered outcome equality with the generated CA11H result for all targets, bounds, fuels and solver budgets. Show that requesting both fields forces neither generic settlement nor the reference. Verify the actual compiled entry point, including inner walk counts.

Compare reference, G's unindexed and indexed settlement, H's direct client and the composition. Include target 120, 240 and 241 with bounds 120 and 60, fuel 90 and 180, a weak guard, zero and a small losing case. Charge setup and collection. Include a deliberately forced second walk. Give a recommendation by workload, with no automatic threshold.

## CA20B

**Share the route of a conditional plan.** Execute CA19B's splits once per reachable prefix, carry decisions and remaining fuel and invoke the fixed-word solver only at reached blocks. Prove equality to `from-store` for arbitrary plans and incoming decisions. Relate CA19A's and B's different guard translations by ordered readout. Keep a cut before an unaffordable split without enumerating descendants.

Count route inspections and solver calls on a full tree, a long stem and contradictory presets. Give a closed control for zero fuel and two open branches. Show why a global depth check loses the early success. Separate construction of the plan from execution and ensure skipped branches are not forced.

## CA20C

**Generalise the completion table.** Use CA19B's words and a finite list of distinct requested keys covering the plan. For sufficient fuel give mutually inverse maps between satisfying total assignments and successful path occurrences paired with consistent completions. Account for presets, repeated keys, guards and unused variables. At finite fuel partition successful, failed and stopped assignments, or give the exact additional evidence needed.

Check the [three-bit order example](REVIEW-AGDA-AFTER-653.md#a-limit-on-the-order-of-completions). Prove a permutation, exhibit the failed list equality and give a sufficient condition for literal order. Distinguish total assignment order from ordering the path projection. Include a constant return function.

## CA20D

**Resume stopped prefixes in order.** Start from CA19B's actual plans. Replace the flat unpaid-branch list by an ordered account storing one residual per stopped prefix with decisions, position and unpaid work. Prove equivalence of cut detection and that adding fuel in place gives the same ordered outcome as a fresh run with the sum. For a partially paid block either retain its actual progress or explicitly charge replay.

Use two zero-width leaves below one open split, an unaffordable failing subtree before a right success, aliased keys and a stop inside a block. Refute appending new successes at the end. Count saved entries on a depth family. No reliance on B.

## CA20E

**Count the actual runtime's completions with private bits.** Connect CA19C's noted results to CA19E's weight theorem and attach a CA19D alternative to each successful position. Prove that the weighted sum after local removal equals tagged readout length before removal. Retain visible reindexing and branch tags. Separate results at this fuel from eventual totals. State precisely which distinctness claims follow from `one-position`.

Test different local widths, a local fixed by a visible bit, identical returns and a cut. Show why one global factor fails and why x or y with local y violates uniformity. Keep the theorem inside the supported fragment.

## CA20F

**Separate guard support from status evidence.** Starting at CA19F's checked package derive the keys actually read by the sum. Prove that this smaller set suffices for the hint's soundness. Keep independent price evidence for all draws or return unknown status and settle. Instantiate on `wider` with its unused open draw and a dependent draw that repeats a key. Check both equations and the reason given on fallback.

Remove a genuinely used key and make the control fail. Reject the tempting rule that an unused bit costs zero. Compare inspected keys and solver work, including discovery of duplicates. No change to the real generator.

## CA20G

**Repair the interruptible steps together.** In addition to the normal private paths own only the necessary Agda files within `agda/clients/CA17B/` and `agda/clients/CA18F/` and the count assertions and output labels in `agda/ca19k/run.py`. Use CA19K.Once's opaque single match without importing a downstream study into its dependencies. Preserve both APIs and recheck all downstream proofs. Keep the old measurements as historical data. Do not change their meaning or overwrite them.

The current driver explicitly expects three advances for c and l. Require one per intended advance in both repaired versions. Preserve the original defect as a disposable mutation and verify it is detected independently of the repeated-request control. Check the 47 versus 141 case and the longer sessions. Test labels, replies, phases and interrupted transfer. Inspect generated code and counters at low optimisation, then check the normal build. No change to charging policy.

## CA20H

**Repair report sharing in pruning.** Additional ownership is limited to necessary files under `agda/clients/CA15E/` and any obsolete repetition assertions in `agda/ca19h/run.py`. Use an opaque single match or equivalent checked boundary around `visit`. Keep its semantics, structural recursion, certificate and existing API. Run the dependent CA18B and CA19F/G/H clients. Preserve historical reports and samples.

Demand answers alone, status alone and the joint outcome. Separate repeated pruning from legitimate status recovery. Measure inner calls and check a deliberately unfolded mutation. Inspect CA19F's `quick` under forced joint demand and report any independent duplication there without editing it. Include a zero-visit refutation and a nontrivial success. No dependence on A or G.

## CA20I

**Report actual transitions in one execution.** Add a private counted version of CA11J's list request. Prove projection to `more`, equality of the reported number to CA19J's `used-by` and additivity over histories. Obtain count and reply from one traversal without running the specification. Verify inner call counts against the uncounted reader while forcing both projections. Keep proofs out of the executable closure.

Test zero quota and zero demand, early satisfaction with unused quota, failures following the last answer, exhaustion and a request ending during reopening at the granularity supported. Show a history where adding quotas is wrong. Detect a second counting walk as a negative control.

## CA20J

**Minimise the exact checkpoint.** Use CA19J.Runs.`serve-is` to reconstruct the served pair from the fixed tree, first limit and spent transitions T. Separately prove the fresh session returns at most T answers after T transitions and try public replay with demand T + 1 and quota T. Prove all subsequent replies agree. Distinguish sufficiency from minimality. Treat the number spent as supplied by the landed specification. No dependency on I.

Test empty history, zero work, duplicate values, exhausted suffix, unpaid failures and one step either side of a yield. Give a counterexample to using submitted quotas. Specify what validation is possible for an arbitrary stored number and what query identity must accompany it.

## CA20K

**Replay across stores.** Use CA19I and CA11J.RoundsStoresCertified directly with CA19J's original three-field checkpoint. Replay a valid list history's checkpoint into the compressed reader. Compare any subsequent requests by answers, status and certified origins, without equating internal state representations. For the reverse direction derive a suitable history from reply correspondence or state the exact missing hypothesis.

Test a page of equal values, a failure-only gap and different first limits. Exchange a branch label to demonstrate a defective reader. State whether an internal change in transition costs invalidates a persisted checkpoint. No new private-name reflection.

## CA20L

**Replace repeated independent subsearch by a proved product.** Use CA19L's generated `loose` family. Investigate computing the second number's complete answers and prices once and selecting by each caller's actual remaining budget. Prove the branch order, multiplicity and cut including failed paths. Preserve spare fuel if the selected observer sees it. Compare against fresh searches and the existing checked first-record replay. No shared cache.

Include p = 60 at limits 120 and 180, a low limit, extra caller decisions and a dependent triangle that must be excluded. Charge precomputation and retained rows. Give a break-even or negative result under the actual client schedule.

## CA20M

**Certify the price of a second generated guard.** Start with CA18B's fee query and CA19H's `after-both` and `zero-decides`. Identify the structural condition on a generated two-draw tree giving a direct exhaustion test. Prove a status theorem for the fee query and compose with its actual answers. State the exact scope of any reusable rule. No dependency on A or F.

Test target below the fee, impossible high target, a successful boundary and fuel one short. Exhibit an early rejection and a shared key that invalidate an overgeneralised bound. Keep generic settlement for uncertified cases.

## CAF8

**Split the audit without sharing interfaces.** Prototype two isolated root jobs and a final verdict outside CI on clean copies. Derive an authoritative root and role manifest once from tracked sources. Each job must build all evidence for its own closure afresh. Reconcile exact coverage, roles, pin, base and source identity, retaining both audit classes and all global checks. Keep CAF7 worker interfaces out of both audit jobs.

Test missing and duplicated roots, changed inventory, mismatched revisions, forbidden import, stale evidence, worker failure and an absent verdict. Compare diagnostics and verdicts against the current gate. Use three paired clean trials if resources permit. Report longest job, wall time, aggregate runner time, duplicated dependencies and peak memory. Model the joint effect with CAF7 separately using the historical distribution and label uncertainty. No workflow or gate edits.
