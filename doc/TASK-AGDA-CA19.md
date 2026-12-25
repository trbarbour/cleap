# CA19 and CAF7 — solver clients, search readers and checking costs

25 December 2026 · [Review](REVIEW-AGDA-THROUGH-652.md) · [Stream](STREAMS.md#agda-after-ca18)

## Dispatch

**All thirteen tasks can start independently.** Claude chooses concurrent worktrees and threads according to available capacity. The old four-slot limit is retired. Check local claims, landed groups and the other stream before allocation. One owner per code. Prefer A, B, C, F, H and I for architectural value and start CAF7 early when a timing host is available. The others can start alongside them. No task waits for a sibling.

Start every new worktree from [#652](https://github.com/trbarbour/cleap/tree/c353322ba229bb862f5ac0eda121e833d5f614bd) at `c353322ba229bb862f5ac0eda121e833d5f614bd`. Read this brief separately. Use only that tree for imports, generated examples, measurements and expected results. Avoid assumptions about pending branches. Keep builds isolated. Preserve existing owners and fixes. Do not change shared code, older studies, inventories of other tasks, generator, selectors, pins, infrastructure, Lean or coordination files.

Scale down new starts if reviews or repairs accumulate. Stagger expensive local checks by memory capacity. Reserve exclusive measurement slots per host across streams. Let one coordinator publish ready work and refresh only selected changes. Follow [integration rules](../CLAUDE.md#pull-request-integration) and [CHECKS](CHECKS.md) as actually in force. The pilot limits integration groups independently of local threads. No manual batch, mixed stream batch, wait for companions or admission-rule change. On selection recheck dependency changes and repeat checks against the integration base. After landing, compare the reports before proposing any shared API.

## Common acceptance

* For CA19A own only `agda/clients/CA19A/`, `agda/test/refused/CA19A/`, `agda/ca19a/`, `agda/caf3/inventory/CA19A.tsv`, `doc/reports/REPORT-CA19A.md` and `doc/trace/CA19A.md`. Substitute the code throughout. CAF7 owns only `agda/caf7/`, its report and trace. Use private modules and drivers. Keep mutations and generated build products in disposable copies.
* Follow the [two-class audit](ARCHITECTURE.md#agda-audit-classes-and-strictness). Checked Agda uses `{-# OPTIONS --safe --cubical-compatible #-}` and fatal warnings. No holes, postulates, unchecked recursion, full or erased clients or support imports into core. Strict stays in declared measurement support. Review each proposed inventory role and reason from `python3 agda/caf3/gate.py propose`. Run `agda/caf2/run.sh roots` for each new core root relative to agda.
* Check discovery, diagnostics and passing twins. Include `-- expect:` and explain each refusal. Run focused tests first, then all eight parts on clean tracked sources with `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh` before handoff. Check the trace. Document manual tests separately.
* State the quantified contract, actual landed definitions used, smallest separating example, commands, evidence, limitations and recommendation. Supply executable negative controls. A checked counterexample and strongest corrected result are useful. A parallel model without a bridge does not settle a claim about an existing reader or solver.
* For measurements verify outputs first, use matched forcing and inputs, fresh runs, interleaved variants and warm-up. Publish raw data, medians, spread, memory method, timeouts and build flags. Aim for seven timed rounds for small clients. CAF7 specifies its own expensive trials. Keep instrumentation separate and performance thresholds out of CI.

## CA19A

**Solve a fixed word with aliases.** Compile CA18D's key word and initial lookups into CA15A's existing position guards. Use one equality to the first occurrence for each repeat and one constant per preset representative. Prove consistency iff the added guards hold, then ordered readout equality with the actual paths and outcome at every fuel. Supply inverse occurrence maps before projecting the return value. Charge CA18D's need even on contradiction.

Test empty, all preset, shadowed decisions, reversed order, incompatible guards, repeated visible results and one unit short. Replay the 13,662 cases against the new translation. Mutate the fuel to word length and omit a repeat equality separately.

## CA19B

**Let one draw control the next.** Implement the [conditional example](REVIEW-AGDA-THROUGH-652.md#the-first-conditional-draw) with a landed search and the constraint store. Use two ordered branches with separate row shapes or an explicit unused marker. Prove the exact ordered path observation for arbitrary keys, incoming decisions and fuel, including order, multiplicity and cut. Show separately how a caller requests completions. Use CA15A or CA13H directly, with any necessary local alias handling.

Reproduce the 729 cases and explain the 18 and 90 counts. Make all leaves return 7. Add a failing continuation that remains stopped at small fuel. Refute padding by a free bit and charging maximum depth in advance. Identify the induction needed for a second conditional.

## CA19C

**Link residuals to the runtime.** Compose CA15B's `searched` and CA18C's `whole` for a common context. Give each runtime success position the region from which its completions arise. Prove that expanding those regions and filtering agrees in order with narrowing and reading out. Name the extra evidence needed when a runtime value erases the region. Demonstrate why reconstruction from a bare list would fail.

Test a left cut with right success, identical visible values, one wholly contradicted region and two successive filters. Relate resumption to `resumed`. Distinguish replacing a stopped entry in situ from appending all later answers.

## CA19D

**Hide branch-private unknowns.** Extend CA18C privately to two alternatives sharing a visible context with different numbers of local bits. Use CA15D's fresh extension and supported hiding. Prove commutation of visible refinement and projection by explicit reindexing. Compare existence, tagged completions and visible rows, recording precisely where multiplicity changes.

Use zero versus two locals, an unconstrained local, one constrained by a visible bit and a contradictory alternative. Reject a condition mentioning a hidden bit. Mutate the renaming to alias two branches' locals and give a separating client.

## CA19E

**Count without materialising every completion.** Combine CA18H's extension laws with one CA18C residual family. Choose a class with both free and forced bits. Compute tagged completion counts by summing over alternatives and applying a proved free factor where valid. Prove equality with the length of actual narrowed readout. Show which intermediate lists are avoided. State any remaining enumeration.

Recover the 2, 4, 1 example after refinement with separate observers. Include zero children, a shared bit and a condition leaving unequal numbers of extensions per parent. Reject multiplication by the domain size after arbitrary filtering. Do not count proofs.

## CA19F

**Check a generated guard package.** Make a private producer and checked consumer for CA18B's sum fragment. Package the parsed guard with both term and tree equations and coverage of its referenced keys. Instantiate the landed pruning theorem for a generated client beyond the two reported examples. Use private declarations. Keep reflection outside the trusted argument by requiring Agda to check the result.

Exercise a repeated variable, a weakened context and a failed tree that hides its target. Change a binder reference, swap the target and submit an unsupported product. Require rejection or an explicit fallback to ordinary execution. Record which evidence still needs per-query work.

## CA19G

**Remove repeated hint discovery.** Within CA18B's payment instance build an index from decision keys to unknowns and precompute reusable range summaries. Prove lookup agreement including misses and prove that each reused range remains valid after a branch decision. Test the two changes separately and together. Keep the guard reader unchanged.

Compare targets 120, 240 and 241 at bounds 120 and 60, a small losing case and a weak guard. Charge construction, lookups, propagation and status settlement. Compare ordered outputs at low and sufficient fuel before timing. Include stale range and key collision controls. Report retained memory. A saving in node count alone is insufficient.

## CA19H

**Settle payment status without a second walk.** For the actual generated CA18B payment family, investigate a direct status test from the two bounds and fuel. Start from CA11H's existing results and identify exactly which equality connects their tree to `Payment.same-result`. Prove full outcome equality with the reference while avoiding a forced reference traversal in the compiled client. If the formula needs a freshness or shape hypothesis, expose it.

Test zero bounds, fuel just below and at the boundary, no model, and the recorded 241, 120, 60, 90 case. Instrument a deliberately retraversing version as a positive detection control. Check compiled demand separately from definitional equality. Exhibit an early-failure tree outside the fragment.

## CA19I

**Transport the actual occurrence reader.** Use CA11J.RoundsStoresCertified's `same-given` and `answers-by-rounds-in` with CA18A's `certified-source`. Prove by equality induction how list membership, its ordinal and the source reader move under substitution. Instantiate for both stores and arbitrary request lists from the public start. Derive the same origin at equal ordinals across two different page splits. Avoid a new sorting argument or a general axiom about equality proofs.

Test identical values on different branches, empty replies, early cuts and a different first limit. Swap equal-valued origins to separate the theorem from outcome equality. Reuse landed proofs without adding private-name reflection.

## CA19J

**Specify a portable page mark.** For a fixed query and order, prove which suffix of CA17A's order is identified by first limit and delivered count. Use CA18A for actual rounds. Give two histories with equal marks and different next replies to the same small quota. Distinguish an ordinal, an exact continuation and a replay log. Prove a sufficient replay contract for one of the latter two.

Include zero quota, failures before an answer, equal-valued occurrences and a mark applied to different inputs. Reject an out-of-range mark or specify its meaning. Account for work repeated on replay. No persistent format or shared session edits.

## CA19K

**Measure interrupted reopens.** Compile a private CA18F client with a forced summary of replies. Verify list and compressed results against the landed microstep relation. Measure crossing a wide frontier in one request and in small requests, recording maximum per-request elapsed time as well as total time, allocation and live data. Include deep shared keys and early splits.

Pause before, during and after transfer. Compare old atomic work only at translated quotas. Find a case where spending the upper bound changes the reply or prove the precise conditions preventing that. Detect duplicate evaluation with a deliberately repeated call. Draw no worst-case latency conclusion from samples.

## CA19L

**Validate a replay hit on a real workload.** Pick a landed generated query that revisits the same tree under different caller bindings. Implement one private CA18E completed-round record. Prove the restored state gives the same next request as fresh execution. Include the identity of incoming deferred work or validate the preceding history. Measure checking, rebasing and storage against recomputation including misses. If no natural repeated subtree is found, document the searched inputs and bound the opportunity before using a synthetic control.

Change one missed key, a failure-only read, an unrelated binding used next round and the growth history. Compare labelled replies. Reusing an old caller's path must fail a test. Recommend against a shared cache unless savings survive validation.

## CAF7

**Can independent Agda source checks run concurrently?** Use CAF6 and the actual check scripts. Identify the shared source work on the longest jobs and its dependency order. Prototype an external runner on disposable clean copies with separate writable interface trees. Preserve every root, warning, class, refusal and expected diagnostic. Do not install or edit the runner in CI.

Compare serial and two-worker runs, adding four workers only if memory permits. Use at least three paired clean runs on an exclusive host if practical. Record total CPU, wall time, maximum aggregate memory, repeated imports, worker failures and the predicted effect on the longest job. Report insufficient evidence if resources prevent repetition. Inject a failing source, missing root, killed worker and stale interface. Require failure in each applicable case or show how stale output is excluded. Distinguish stable diagnostic attribution from nondeterministic finish order. Recommend adoption only after an equivalent verdict and a material end-to-end gain.
