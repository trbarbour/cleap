# Agda assignments after #474

Read the [independent review](REVIEW-AGDA-THROUGH-474.md) and [joint report](reports/REPORT-CA10J.md). All ten assignments can start on landed main. Match existing work before assigning. The two-class audit policy is approved. No task needs another new branch, deployment of the gate or an upstream change.

## Common brief

* Use one owner, worktree, branch and PR per task. CA11 authors own only `agda/clients/<CODE>/` for checked modules, `agda/test/refused/<CODE>/` for expected refusals and `agda/<lowercase-code>/` for scripts, copies made at runtime and isolated drivers. CAF3 owns only `agda/caf3/` under Agda. Each author also owns `doc/reports/REPORT-<CODE>.md` and `doc/trace/<CODE>.md`. Use the full task code, e.g. CA11D. No symlinks. Leave existing modules, measurements, CI, pins and shared documents unchanged. Apply proposed edits to clean temporary copies only.
* Follow [CA8 §4](TASK-CA8.md#4-foundational-safeguards). Use first line `{-# OPTIONS --safe --cubical-compatible #-}` and fatal warnings. Exclude postulates, unchecked recursion, replacement implementations and new assumed laws from verified code. Keep I/O and diagnostics isolated. Pair refusals with accepted twins and exact `-- expect:` and where useful `-- because:` lines. No new full or erased Cubical clients.
* Run [agda/scripts/check.sh](../agda/scripts/check.sh) and [agda/caf2/run.sh](../agda/caf2/run.sh) with `roots` and every new verified-core root relative to agda. Declare [executable support](ARCHITECTURE.md#agda-audit-classes-and-strictness) separately. Record its imports and review them under the support policy until CAF3 is available. Record roots, effective modes and exclusions. Recheck on proposed transformed copies too. Never treat a missing verdict as a pass. Run standalone scripts separately. Report any affected live claim immediately and continue unrelated work.
* For performance comparisons use the same pinned toolchain, host, generated layout, input, path budget and observation. Validate ordered output and status against the reference first. Use [CA10J](../agda/ca10j/joint.py) as the baseline, including triangle 128 at fuel 64 and 129 and upTo 1500 where applicable. Record command, machine, flags, limits, one warm-up, seven interleaved samples, median and range, CPU, elapsed, allocation and sampled live memory. Record censored cases. Reserve exclusive timing slots per host while proof work continues.
* Supply base and tested revision, replay commands, positive and negative controls, raw evidence, trust boundary, limitations and recommendation. Distinguish checked, compiled and conjectured claims. If blocked, isolate the smallest obstruction, finish independent cases and state the residual obligation. Preserve the production and contact decisions for Tim.

## CA11A

**Isolate the answer interface**

Start from [CA10A §4](reports/REPORT-CA10A.md) and the extraction script. On a disposable copy split out the observation types and list-only score lemmas. Re-export for old clients. Give a reproducible proposed patch or transformation and report the minimum changes to generated-code checks, closure snapshots and historical replay scripts.

Compile a consumer that takes two providers of one expression without knowing a query, tree or scheduler. Check both source and generated imports. A negative control that imports the scheduler indirectly must be caught. Exercise a score, a position lookup on duplicate answers and an absence query. Show why an empty cut cannot provide that last guarantee. Retain evidence needed at runtime. Measure the cost of linking each provider separately. Do not change the shared runtime in this PR.

## CA11B

**Measure demand with a stable reference**

Keep an explicit copy of the strict pattern-matching join, independent of Runtime.join. Compare to CA10C's projection-based join with both stores. Prove ordered outcome equality for all finite inputs and budgets. Inspect emitted code and demonstrate a behavioural distinction on the current backend. A disposable replacement of Runtime.join must leave the strict control strict. Identify any other CA10 scripts assuming the old definition.

Separate status only, head only, first k, all values then status, and status followed by rendering. Pair a cheap left cut with a large right subtree, then swap them. Use fresh split identifiers and enough remaining path depth to make the expensive side observable. Include early success, late success after failures, total failure and exhausted status. Use profiles or forced work counters alongside wall time. Keep output demand fixed within each comparison. Report whether the compiler short-circuits and any space or status-first regression. Supply a proposed migration and replay order.

## CA11C

**Compress long decision paths**

Build a persistent compressed bit trie. Describe edge labels, terminal bindings and splits at an exact prefix or first disagreement. Retain a cheap empty state. Prove the three CA9B laws and agreement with list lookup under updates. Derive ordered search equality including cuts by relating both successors separately. Test empty keys, internal terminals, keys in either insertion order, shadowing, divergent final bits, repeated decisions and sibling leakage.

Run against the unmodified list and CA10D trie with the same join, generated layout and demand. Include Late at 1,000, 10,000 and 100,000 calls, upTo and triangle. Count comparisons, splitting and copied nodes separately. Examine retention of long backing words. Vary the number of choices independently of common-prefix length. Reject a recommendation based only on fewer nodes. If the list still wins for sparse decisions, report the crossover and leave automatic selection open.

## CA11D

**Make store and scheduler changes commute**

Use CA10J.Linked, Agreement, Progress and RightFirst. Prove a general pointwise uniqueness lemma for any two position maps into one target with the same reading. Derive the square that grows the budget and switches order in either sequence, at cuts too. Give a reader equation for answers-by after reindexing positions along one-outcome. Distinguish the induced reference reader from an independently implemented operational reader. Instantiate one square involving the trie. State exactly which equalities of witnesses are needed.

Run the unchanged position client with an optimised provider and the opposite order on two-zeros and a repeated-value workload. Include a cut source and completed target. Demonstrate that changing just one label assignment defeats the square although the printed values agree. Keep the translation fixed throughout each positive test. Report whether any part needs more than injectivity of the target reader. Do not assume equality of functions or global uniqueness of identity proofs.

## CA11E

**Price individual occurrences**

Define a price by recursion on a Runtime derivation, counting only fresh decisions on that path. Show that a derivation is in the image of the sound reader at fuel f exactly when price ≤ f, for arbitrary starting decisions. Provide both maps, prove the returned position reads back correctly, and derive uniqueness. Transfer through one fixed translation. Keep the separate whole-tree need bound.

Specialise to full triangle. Derive the price by cases and check the count in [§2 of the review](REVIEW-AGDA-THROUGH-474.md#2-fuel-multiplicity-and-a-boundary-case) including n = 0, fuel n and n+1. Aim for a checked count theorem. If arithmetic dominates, give the checked price specialisation and exhaustive small comparisons with the remaining counting lemma stated explicitly. Test a repeated already decided key, unequal prices for equal values, an empty failing tree and a cut with all successes already present. Explain which part could guide a scheduler without enumerating the tree.

## CA11F

**Resume a bounded search**

Give a finite search machine an explicit frontier of pending work. Fix left-first order and the original per-path fuel for each run. Add an independent quota for machine transitions. Store the relevant branch decisions and remaining path budget separately in each pending item. Do not rerun the root to resume.

Define a denotation of a suspended state including emitted answers, pending suffix and accumulated cut information. Prove one-step preservation, composition of two quotas and agreement of a drained state with Runtime.search, including order and status. Supply a decreasing work bound or a constructive draining argument. Preserve an occurrence witness across a pause on duplicate leaves. Keep suspension separate from a path cut. Test zero quota, pause between siblings, no successes, repeated decisions and the failure-only residual from the review. Compare many short slices with a single run and measure retained frontier size. This task does not require increasing the original path fuel or modelling infinite trees.

## CA11G

**Link a generated match to dependent bind**

Start from [CA10G](reports/REPORT-CA10G.md). Choose a generated case on a demanded computed numeral whose arms perform different searches. Begin with an existing supported match and then use a shared value in the continuation. Identify the exact observer and the computation it forces. Exhibit the connection to Runtime bind by reduction or a proved correspondence. Apply dependent≅ to derive the labelled source comparison via a named translation. Use dependent-least to identify the final lookup.

Check two intermediate values giving the same final result, a failing selected arm, an unselected failure and a repeated identifier. Contrast an unused failing binder that still succeeds. A strict sequencing argument must fail there. If the generator blocks the general case, retain the smallest verified instance and show precisely which generated equation or demand rule is missing. State whether CA9C's fixed-side argument or the stronger restart result was necessary. Make no changes to Lean or to the shared generator.

## CA11H

**A bounded change-making query**

Model paying a target t with at most b one-unit coins and c two-unit coins. Generate a query returning (x,y) with x ≤ b, y ≤ c and x + 2y = t. Draw each count once and share it between test and result. Use a failing guard for rejection. Use the supported fragment and a private registry. If multiple variable inputs impede translation, fix one bound first and state the remaining gap.

Link a generated instance to its source and obtain a certificate at arbitrary fuel. Independently enumerate the integer solutions without calling either search. Compare exhausted bags, multiplicities and an impossible target. For cuts use a separate path model or checked reference. Test a guard that redraws x and can emit an invalid pair. Measure feasible, impossible, sparse and early-success instances across the four landed engines. Record failure and decision counts, first answer or absence, status and full consumption. Compare to direct enumeration as a cost baseline, labelling its different algorithm. Report what a user would still have to prove or trust to write this query.

## CA11I

**Repair the memory comparison**

Reproduce CA8's measurement on clean copies. Vary the launcher's resident footprint at spawn and independently the child's allocation. Include a minimal executable, an empty request and the same nontrivial request on each of the three clients. Test whether a launcher floor explains the old observations. Distinguish fork or exec effects from memory of the running client. Document OS units, process scope and any sampling bias.

Provide a replacement measurement command with raw process RSS where meaningful, RTS held memory, bytes allocated and peak live data in separately labelled fields. Separate build and run, ordinary and frequent-GC runs. Check outputs and failures, including a killed child. Compare with CA10J's harness on an identical executable. Supply a proposed correction to CA8 §6 and measure.py preserving old data. State which conclusions survive if the original figure cannot be reconstructed. No timing thresholds in CI.

## CAF3

**Prepare a two-class audit for Agda**

Implement the [approved policy](ARCHITECTURE.md#agda-audit-classes-and-strictness) as a runnable candidate in `agda/caf3/`. Start on main containing #479. Retain the common ownership and handoff rules. Keep CAF2 unchanged as a reference. This assignment authorises an executable-support exception for Strict. It leaves the core allowlist, live CI and toolchain unchanged.

### Inventory and enforcement

1. Replay [CAF2](reports/REPORT-CAF2.md) on the [68 CA10J roots](../agda/ca10j/roots.txt). Record the baseline revision and closures. Reconcile those roots with all current project paths, including the join trial's wider selection. Distinguish roots from their dependencies. Track expected paths independently of the files' first lines. Account for moved, new, deleted and reclassified modules. Require an explicit reviewed inventory change for a new root or a demotion from core. Provide a workflow for concurrent additions.
2. Mark `CA10F.Program` (direct Strict import) and `CA10J.Program` (via F) as executable support. Audit both positively. Preserve their rejection when submitted as core. List drivers with foreign bindings, provisional modes, refused cases and isolated probes separately with reasons. Unknown paths must fail inventory validation. Keep deliberate compiler reproductions out of the pilot.
3. Resolve every dependency using fresh graphs, paths and effective interface options. Retain CAF2's path uniqueness, source correspondence, library restrictions, warning, postulate and compiled replacement checks in **both** classes. Apply the importing module's own permissions at every edge. A support root cannot confer its extra builtin on a core dependency. Check every shared module as core wherever required, regardless of root order or cache reuse. A core-to-support import fails even if the support module uses no extra builtin.
4. Record revision, root, class, reachable modules, builtin dependencies, effective policy and exceptions in machine-readable results. Diagnose the offending path from root through importer to forbidden dependency, with a reason. Report separately a policy violation (exit 1) and an incomplete check (exit 2). Both fail CI. Only a complete passing inventory and audit can return 0.

### Acceptance tests on disposable copies

| Case | Expected result |
| --- | --- |
| Original 68 roots, then the two Program roots under their declared classes | Core verdicts unchanged. Both support roots pass. Show where Strict enters. |
| Core imports Strict directly, through another core module, or through either Program | Reject each route. Repeat the indirect case starting at a support root. |
| Core imports an otherwise harmless support module | Reject. Reverse the edge in an acyclic twin and accept. |
| Support imports an unapproved builtin such as `Agda.Builtin.IO` | Reject. A support consumer forcing just a numeric accumulator passes. |
| A core dependency with a forbidden Strict import is visited first from support, then from core, and in reverse order | Same verdicts and reported boundary in both orders. |
| Dropped root, unclassified addition, changed header or silent demotion | Fail even if the remaining roots pass. |
| Multiline warning override, weakened library flags, ambiguous path, missing interface or checker crash | No green verdict. Distinguish a demonstrated violation from missing evidence. Include a passing twin for each mutation family. |

Run a compiled count-and-sum example against independently expected values, including an empty result and a cut. Confirm a first-answer request does not call the total consumer using a trace or demand probe. Report the evidence separately from the dependency audit.

### CI candidate and handoff

On a temporary copy, add a dedicated audit part alongside the seven parts after #479, including `studies1` and `studies2`. Cover `agda/scripts/check.sh`, route selection, the workflow matrix and aggregation. Test a missing or skipped required part, both failure exits and an unchanged documentation-only route. Measure cold and warm costs. Submit clean replay commands, inventory, results and proposed integration changes with the report. The coordinator reconciles newly landed roots before enabling the gate.

## Joint review after landing

The coordinator owns the subsequent integration PR. Reconcile the root inventory on the combined tree and replay all checks. Use A's consumer with D's label tests. Compare H on the existing engines and C's store under B's separate demands, with I's units. Use E's prices to test the distinction between a quota pause, path cut and exhaustion in F. Compare G's demand premises with H's actual guard. Record any unmet dependency explicitly. Keep unaffected results reviewable separately.

Bring back a decision table for the interface, join, store and CI gate, with costs and rollback paths. If authorised to migrate, freeze the strict control first, isolate interface changes, keep store and join independently selectable and revalidate the inventory after each change. No automatic promotion or change of foundational policy.
