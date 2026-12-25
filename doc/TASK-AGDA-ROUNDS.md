# CA17 — independent Agda studies of search clients

25 December 2026 UTC · [Review](REVIEW-AGDA-AFTER-564.md) · [Stream](STREAMS.md#agda-after-the-shared-changes)

## Dispatch

The CA11J changes through #568 and CA14G have landed. Preserve existing owners, including local branches invisible on GitHub. Check their actual scope before allocation. The old CA14 checkpoint on the shared stack and CA13 has cleared. Do not repeat completed work. CA15A still waits for reviewed, landed CA14C.

Offer **CA17A, B and C** to spare threads now. Start at most three new local branches in this batch, counting parked work and submitted PRs. If a question already has an owner, substitute D, E or F in that order. Refill a slot after a landing or explicit withdrawal. Defer publication while integration needs attention. Give completed earlier work priority. Have one coordinator select at most one CA17 PR at a time for refresh, review and integration. Reassess capacity with the other stream. These are workload limits, independent of proof dependencies.

All six use [the same landed revision](https://github.com/trbarbour/cleap/tree/8aa4ec432e3293efcbafcf96b9b49d281f0ff539) (`8aa4ec432e3293efcbafcf96b9b49d281f0ff539`). Read these instructions separately. Start each worktree there. Do not import, cherry-pick or assume results, measurements, expected tables or generated artefacts from any pending branch, including #580 and #582, a sibling or locally parked work. Use CA14G directly. Keep the baseline fixed until selected. No changes to shared code, generator examples, workflow, pins, Lean, current selectors or existing study scripts.

## Common acceptance

* For CA17A own only `agda/clients/CA17A/`, `agda/test/refused/CA17A/`, `agda/ca17a/`, **`agda/caf3/inventory/CA17A.tsv`**, `doc/reports/REPORT-CA17A.md` and `doc/trace/CA17A.md`. Substitute the full task code throughout. Use private module prefixes and registries. Include only the task's own inventory. Test mutations on disposable copies. Keep checked modules under clients and foreign drivers and scripts under the lowercase directory.
* Apply [the two-class policy](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use `{-# OPTIONS --safe --cubical-compatible #-}` and fatal warnings for checked code. No holes, postulates in checked code, unchecked recursion, new full or erased clients or support dependencies from core. Confine Strict to declared measurement support. Use `python3 agda/caf3/gate.py propose` as a starting point, then review each role and reason. A safe header alone cannot classify a module.
* Use focused checks locally. Before handoff run [check.sh](../agda/scripts/check.sh) on tracked sources with `CLEAP_AGDA_BASE` set to the recorded baseline, including roots. Check discovery, expected diagnostics, passing twins and [CAF2](../agda/caf2/run.sh) roots for each new core root. On selection repeat against the actual integration base and review any changed dependencies. Keep every refusal's `-- expect:` and a useful `-- because:` where applicable.
* Provide the exact contract, smallest distinguishing case, replay commands, class and dependency trace, negative controls, limits and recommendation. A checked counterexample plus the strongest supported replacement is valuable. Separate semantic proofs, structural counts and compiled evidence. Reserve exclusive timing slots per host across both streams. Validate outputs first. For comparisons use the same build, forcing and inputs, fresh processes, seven interleaved timed rounds after warm-up, raw records and medians. Separate allocation, sampled live data, residency and elapsed time. Park measurements if necessary and mark incomplete evidence.

## CA17A

**Prove the exact order of the hybrid.** On [CA14G.Rounds](../agda/clients/CA14G/Rounds.agda) with unit increments, prove or refute the [stable ordering conjecture](REVIEW-AGDA-AFTER-564.md#2-price-limits-change-order). For initial limit b order successful depth-first positions stably by max(b, price). Include arbitrary initial decisions. For a completed round restrict to the current limit. Relate the ordered occurrences to the actual emitted bands. A bag bijection cannot establish tie order. Use a finite finishing bound or prove the statement at every finite round.

Derive the special cases of cheapest first and a single sufficiently high limit. Check that changing the initial limit can reorder answers. Use different derivations with the same visible value, a decided root at zero price, two equal-price branches and failures. Reproduce the review's small enumeration independently. Include a mutant reversing a band of equal values that passes an unlabelled check. State precisely what extra correspondence would be needed for an arbitrary partial request.

## CA17B

**Make a round boundary interruptible.** Replace only the private counterpart of [Keep.opened](../agda/clients/CA14G/Machine.agda) with an explicit intermediate state. Process at most one waiting entry per administrative step. Preserve the reverse storage convention, both child decisions and the discovery order. Include an invariant relating the processed suffix, untouched prefix and accumulated child items to the original opening operation. Do not report exhaustion or issue a result from an out-of-order child during the intermediate phase.

Prove that finishing the administrative steps simulates one old raise and that a pause and resume at any split point gives the same completed round. State the conversion between transition counts. An equal numeric quota need not produce the old chunk. Exercise empty, one and several waiting choices, identical values in different subtrees, and a pause after the final entry. Give structural bounds for a single administrative step and the full opening. Verify that a delayed traversal has not merely moved into the next tick. Exclude arbitrary node generation and wall time from the bound.

## CA17C

**Switch once from keeping to restarting.** Define a private controller at completed round boundaries, staying with unit increments. Given a threshold on waiting entries, keep until it is crossed and then use Again for the remaining rounds. Track the last completed absolute limit separately. Base the proof on [changing](../agda/clients/CA14G/Rounds.agda), deriving the actual split from the observed history. Show equality of every returned band and status with the fixed reference and no replay at the boundary. Include threshold zero, exact equality, never switching, no future answers, and two equal answers in different rounds. Demonstrate the duplicate possible on a naive mid-band restart.

Distinguish the mathematical tree from its producer. Compare retaining the root with rebuilding from a small pure input. Prove or explicitly specify deterministic regeneration, including decision identifiers. Measure a bushy cheap-answer case, a chain and a generated query. Report peak before the switch and retained data after it separately. A threshold inspected at the boundary is a trigger, not a hard memory cap. Include the cost of testing it.

## CA17D

**Compress the waiting frontier.** Substitute the landed CA11C compressed store in a private version of CA14G Keep. Compare to the list version directly. Relate pending and deferred items pointwise, including their subtree, residual price and lookup results. Prove the relation survives decided reads, deferral, opening both children, collection and repeated requests at unit growth. Compare chunks and residual order, including zero quota. Check one decision already fixed, sibling leakage and a repeated key encountered in a later round.

Measure retained versions on long common prefixes, widely separate keys and the generated triangle. Contrast peak waiting count with live data, including a case favourable to lists. Use both first-answer and complete consumption. Compare identical demand via the same operation on both stores. Do not import another new opening algorithm or alter the public Engine type.

## CA17E

**Give the walked stream a certified reader.** Use CA13A's existing list-store walk and CA10A's answer contract. Keep the reader in a private client and place proofs that reach the search in a separate module. Specify a consuming fold with terminal evidence and a prefix reader. For each delivered position provide a source derivation via a linked program and show injectivity. When an end marker is observed, distinguish a bounded cut from exhaustion. Prove the exact extra hypothesis for coverage of every source derivation.

Test zero requested, exactly k yields before the marker, a request for k+1, duplicate values and a left cut with right success. Demonstrate a reader holding onto the original stream versus one dropping cells, or give a precise outstanding measurement plan. Record which imports the reader alone needs and why. Leave CA16A's compressed walk and any shared interface decision untouched.

## CA17F

**Does a compiled client run a request more than once?** Build a local record-returning wrapper around [CA14G.Demand](../agda/clients/CA14G/Demand.agda) and its underlying Keep.ask. Compare consumers of the answers alone, state alone and both. Try a direct match, a named helper and an opaque boundary. Establish the same pure result for matching demands. Compare actual work with a deliberately duplicated implementation and a shared positive control. Keep measurement code separate from proof dependencies.

Use at least a cheap first answer beside costly work, a generated triangle and a request that stops at a round boundary. Count forced nodes or comparisons independently of allocation and inspect emitted code. Test zero work without dividing by zero. Explain what forcing the result fields changes. Determine whether a byte threshold can miss a repeated evaluation. Recommend the smallest robust regression check for the pinned backend. No edits to existing benchmarks, CA14B, CA11J or the compiler.

## After review

Compare the ordering, scheduling and cost evidence before combining any experiments. Require fresh proofs for combinations. A controller proved at whole-round boundaries cannot be moved into a partly opened frontier by assumption. Leave shared adoption, policy changes and any external communication to separate decisions.
