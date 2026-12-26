# CA21 — executable checkpoints and operations on answers

[Review](REVIEW-AGDA-CA20.md) · [Stream](STREAMS.md#agda-after-ca20)

## Dispatch

All fifteen studies may start independently from [#708](https://github.com/trbarbour/cleap/tree/c48309a1e6ad5744a1ea54d5d133a3edde6903cf) at `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. Read this brief separately from the worktree. Prefer A, B, C, E, F, I, K, N and O. Claude chooses concurrency according to capacity and local ownership. Preserve existing work, especially CA20M, CAF8 and the individual landings of CA20G and H. No study uses an open PR or another CA21 study for definitions, expected results or measurements. References below to CA20 are confined to C, E, I, J and K on that tree.

Use separate worktrees and build directories. For CA21A own only `agda/clients/CA21A/`, `agda/test/refused/CA21A/`, `agda/ca21a/`, `agda/caf3/inventory/CA21A.tsv`, `doc/reports/REPORT-CA21A.md` and `doc/trace/CA21A.md`. Substitute the assigned code throughout. No edits to shared interfaces, old studies, generator, workflows, pin or dispatch documents. Keep experimental mutations disposable. If a private study exposes a shared defect, report a reproducer and the affected clients.

Stagger full checks and reserve exclusive timing slots across streams. Use the current [single queue](../CLAUDE.md#pull-request-integration) and [integration checks](CHECKS.md). Submit independently. On selection recheck affected imports and controls against the current integration base, particularly for K–M across the pruning repair. Record measurements with the original revision. Never require an old implementation to remain defective.

## Acceptance for every study

- Connect the claim to the named landed definitions. State the quantified observer and hypotheses. Include a smallest separating case, a faulty variant that the check detects and a passing neighbour. If a conjecture fails, check the counterexample, prove the useful restriction and identify what remains open.
- Follow the [two-class audit](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No holes, postulates, unchecked recursion or provisional imports in audited code. Keep Strict in declared support. Inspect each proposed inventory role from `python3 agda/caf3/gate.py propose`. Run `agda/caf2/run.sh roots` on new core roots relative to agda. Verify discovery and expected diagnostics including `-- expect:` for refusal tests.
- Run focused tests then `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh` on clean tracked sources and check the trace. Report commands, results, trusted inputs and checks left to CI. Distinguish proofs, finite tests, compiler observations and timing.
- For compiled studies demand the actual output, compare to an independent oracle, inspect generated calls and count inner work under matched forcing. Measure separately with normal optimisation, interleaved fresh runs after warm-up, seven rounds where practical. Report setup, allocations, live data method, medians, spread, raw samples, flags and timeouts. Avoid performance gates.

## CA21A

**Count inside the compressed reader.** Extend the method of CA20I privately to CA11J.RoundsStores.moreᶜ. Prove projection to the old reply, equality to CA20K.Stores.used-in for compressed sessions, and the history sum against spent-in. Extract the unused quota from the same run. Demonstrate one execution under joint demand and detect a second counting walk.

Include zero demand, zero quota, early satisfaction, a reopening, repeated keys and a failure-only suffix. Compare to list counting on corresponding public starts. Report any extra traversal of compressed decisions.

## CA21B

**Compile a client that saves only actual work.** Compose CA20I.Counting with CA20J.Checkpoint on the list reader. From counted replies alone maintain T and show that restoring it preserves the exact session and subsequent replies after arbitrary histories. Compile a save, discard, restore and continue cycle. Discard the replayed prefix before emitting new answers.

Compare live paging, replay at every page and occasional restart. Count transitions, retained data and any forced reconstruction of old answers. Include duplicate results, a long gap, the last legal T, one past it and a deliberately summed quota.

## CA21C

**Port the smaller checkpoint.** Combine CA20J.restored with CA20K.Readers and Stores for either source and target store. Prove correspondence of the replay page, all following replies and certified origins at equal absolute positions. Use K's specification of spent-in. No executable counter is needed.

Test T = 0, no answers yet, equal values across pages, exhaustion and a changed charging policy. State the exact compatibility condition. Do not infer equality of session representations.

## CA21D

**Bound the work of restoring an untrusted number.** Give a private incremental checker for J's checked resume with a separate work allowance. Return success, invalid or pending with resumable state. Prove that splitting the allowance preserves the verdict and reply and that each call respects its transition bound. Account separately for parsing and arithmetic. Never compute the whole search length first.

Test zero allowance, zero T, T at exhaustion, an enormous overrun on a tiny tree and a valid T for a different history. Reject a checker that confuses pending with invalid. Measure work on repeated interruptions.

## CA21E

**Count the three fates without completing rows.** Use CA20C.Ends and Partition. For covered requests compute the counts of won, lost and halted assignments by weighting each end from its route and incoming decisions. Prove each number equals the corresponding filtered table length and their sum equals the number of consistent assignments. Show how zero halted weight relates to status.

Exercise repeated requested keys, unused bits, aliases, presets, a rejected guard and a constant result. Demonstrate a wide request with few ends and no materialised completion table in the compiled count.

## CA21F

**Characterise literal order.** Give a decidable fuel-bounded version of CA20C.Order.Ordered that inspects only splits actually paid for. Test necessity and sufficiency for equality of the full by-path and assignment lists under coverage. Try the first inversion witness in the review. Relate the all-fuel condition to the existing Ordered predicate.

Include zero fuel, a skipped earlier key, presets, repeated keys, failures and a branch that never opens. Show separately why observing only successes or their values can hide the inversion.

## CA21G

**Select a completion by position.** For CA20C's by-path order construct zero-based selection and inverse rank on consistent total rows, without listing the table. Prove agreement with the actual list, both round trips on their domains and out-of-range refusal. Return the fate and route with the row. Compute the needed block sizes locally.

Test all positions of the three-bit example, a repeated request, preset and unused keys, and a halt. Compare first and late selection on wide requests. A lexicographic selector must fail a control.

## CA21H

**Refine halted ends in place.** Starting with CA20C.Ends on arbitrary trees, enrich each halt with a residual tree and decisions. Prove projection to ends, resumption by g equivalent to fresh f + g, and an explicit partition of each old halted row set among its new ends. Preserve the positions of existing successes relative to each other.

Test a halt before a success, a failed continuation and an already decided split. For an unpaid fixed block relate its many open prefixes to the one remaining price using CA19B directly. Give a counterexample to identifying the number of prefixes with the number of unpaid blocks.

## CA21I

**Count with a nonuniform private constraint.** Extend CA20E's readout privately by a disjunction of one common and one local literal. Derive a weighted count by disjoint visible cases, taking existing equalities and preset bits into account. Prove equality to explicit tagged enumeration for the actual noted runtime. Recover the old count when the added constraint is vacuous.

Use x or y with private y, a forced y, an inconsistent branch and a cut. Reject a uniform multiplier. State whether each case counts paths, visible rows or extensions.

## CA21J

**Count distinct visible tuples.** Fix a projection from CA20E common bits to a visible tuple. Construct a duplicate-free readout with a membership equivalence to existence of a tagged completion, carrying a witness back. Start with one or two selected bits, then generalise if feasible. Avoid enumerating private completions. Track status separately.

Use overlapping projections from different paths, several private extensions of one tuple, equal return values and a later path adding no new tuple. Show why adding per-tag counts fails. State what a cut allows one to conclude.

## CA21K

**Share CA19F's quick report.** Implement a private replacement for Package.quick on both hinted and plain routes. Prove equality of answers and the precise Told result for every offer. Use one match on the report. Count report construction separately from recursion inside CA15E so the test survives a change there.

Force each field and both together in both orders. Include rejection at the root, unknown status, fallback and an explicit double invocation. Compare the complete route as well. Recommend the smallest source repair without editing CA19F.

## CA21L

**Index repeated guard keys.** Start at CA19F's original all-draw key collection. Compute a private indexed alternative preserving first occurrence and the exact ordering used by the solver. Prove list equality or give the precise reindexing and prove equality of ordered outputs and status. Keep the same evidence for skipped work.

Count comparisons, index construction and lookup on distinct, repeated and interleaved keys, including the landed dependent draw example where available. Reject an index that identifies siblings or changes the positional interpretation. Measure the small-input cost.

## CA21M

**Measure partial consumption of payment search.** Compose CA19G's indexed answers and CA19H's payment rule locally for the generated change query. Prove take k and status correct, then measure k = 0, 1, a middle page and all, with and without status. Compare to the reference under identical demand. Keep the rule specific to change.

Include target 120, 240 and 241 at bounds 120 and 60, a short fuel and a weak case. Instrument forced nodes and list tails and include a deliberately strict consumer. Report when even the first answer forces the entire search.

## CA21N

**Derive separation from the source.** Use CA19L.Query, CA10F.Workload and Kics.Supplies. Build a private compositional certificate for independent draws from a small source fragment with arguments and binding. Show that all runtime choice keys lie in the certified regions and derive pairwise disjointness for independent operands. Cover the existing loose family and a second generated or privately translated example with nonconstant arguments.

Test a captured open argument shared across sibling supplies, a dependent bound and harmless repeated keys inside one operand. Distinguish a fixed independent right tree from a family depending on the left value. Refuse unsupported cases conservatively and demonstrate a correct ordinary-search fallback. No generator edits.

## CA21O

**Certify the fee query from the source.** Start with CA18B.Fee.withFeeᴱ, withFeeᴸ and tree-of. Follow CA11H.Linked to obtain the source certificate at every fuel for arbitrary target and bounds. Separately relate the source answers to the bounded pairs satisfying t = (y + suc y) + x. Give both directions, stating the equality and multiplicity actually established. Keep the generated order when comparing search lists. No dependency on CA20M.

Test target zero, the minimum fee, a maximum payment and one beyond it, repeated use of y and an input with multiple answers. Reject a missing fee and an argument swap. If a general link is missing, isolate its precise statement and prove the strongest instance on the landed query.
