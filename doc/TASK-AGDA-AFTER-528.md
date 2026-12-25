# Agda assignments after #528

24 December 2026 · [Review](REVIEW-AGDA-THROUGH-553.md) · [Dispatch](STREAMS.md#agda-during-the-ca13-backlog)

## When to start

1. Offer **CA14A and CA14B now, locally only**, to otherwise free threads. Keep owners available for integration, review and repairs first. Count unfinished and completed-but-waiting work together. Maximum two such branches across this batch. If both are ready, park them. Do not push branches, open drafts or start replacements to fill time.
2. At the first checkpoint, #550, #551 and #553 should be integrated or explicitly disposed of and at least five of the ten CA13 and CAF5 studies landed or explicitly withdrawn. A green or stalled PR still counts as open. A withdrawal is an owner's decision. If a shared change is superseded, review its replacement before release. Recount the whole queue and check for a competing Lean submission or blocked integrator.
3. If the queue is shrinking and the integrator has capacity, release **one** ready CA14 branch for refresh, review and submission. Otherwise wait. After each CA14 landing, admit one reserve in the order C, D, E, F if capacity remains. Keep at most two CA14 tasks between start and landing, with only one in PR at a time during this backlog. Reassess these conservative limits when CA13 clears. They govern the new batch only.

These are workload checkpoints. All six tasks are semantically independent and can finish against the same base even if every pending PR fails. The integrator retains the existing single queue. Never refresh waiting branches together.

## Common brief

Use [#528](https://github.com/trbarbour/cleap/tree/996a0f864889a10246d14cf66635b5794161bcb6) (`996a0f864889a10246d14cf66635b5794161bcb6`) as the fixed implementation tree. Read these instructions separately. Check for another owner before starting. Use a private worktree, module prefix and branch per task. No code, patches, imports, scripts, expected answers or generated artefacts from pending work, CA13, CAF5, CA11J changes 2–4 or siblings. Derive examples and controls independently. If overlap appears, park and tell the coordinator.

For CA14A write only `agda/clients/CA14A/`, `agda/test/refused/CA14A/`, `agda/ca14a/`, `doc/reports/REPORT-CA14A.md` and `doc/trace/CA14A.md`. Substitute each code throughout. No shared edits, indexes, pins, existing tests, inventory, CI, Lean, CU or upstream activity. Run mutations on disposable copies. Keep checked modules under clients, isolated scripts and foreign drivers under the lowercase directory. All six are intended as proof studies. No timing slot or benchmark run required.

Use the [audit policy](ARCHITECTURE.md#agda-audit-classes-and-strictness). Checked modules start with `{-# OPTIONS --safe --cubical-compatible #-}`, warnings fatal. No postulates, unchecked termination, holes, unsafe replacements, new full or erased clients or Strict in core dependencies. Record classes, options, reachable builtins and exclusions. Give each negative case a passing twin, expected diagnostic with `-- expect:` and an explanation with `-- because:` as appropriate.

Iterate with focused local checks. Before handoff run [the clean pilot](../agda/scripts/check.sh) on tracked sources, verify discovery of the new modules and refusals and run [CAF2](../agda/caf2/run.sh) with `roots` on each new core root relative to agda. Coordinate costly checks with other owners. Record the commit, replay commands, proof statements, assumptions, controls, limitations and recommendation. A counterexample to the target is useful. Give the strongest supported replacement and the precise obstruction. At selection rerun affected checks on the refreshed tree. If the gate has activated, include only the task's own required entries under the reviewed policy.

## CA14A

**When can a cut be certified to hide failures only?** Use landed [CA12A](reports/REPORT-CA12A.md) and [CA12B](reports/REPORT-CA12B.md). Define a proposition on the actual waiting items of a layered run saying no item has a successful derivation under its saved decisions. Relate it in both directions to no further successful occurrences at any larger budget. Use labels or positions so an extra copy of an existing answer cannot disappear in a set comparison. Account for the decision already made entering each waiting child.

Prove stability of the answer list under all further resumes given the certificate. Distinguish a nonempty waiting layer with this evidence from exhaustion. Check an empty layer, an all-failure residual after success, a delayed duplicate, a decided key with zero fuel and a first resumed success at exactly one extra unit. Remember that `resume g` adds g+1. If the converse needs a finite bound, construct it. Keep any complete traversal used in the proof separate from the runtime. Explain when a client could supply cheaper evidence.

## CA14B

**Can a policy consume a bounded search without having access to past states?** Build a private loop over CA11F Machine and [Work](../agda/clients/CA11F/Work.agda). Pass the policy a collected chunk, phase and private client data only. Let it stop or request a positive transition quota. Specify what is returned on early stop and always release the last buffer on completion. Keep states inside the loop. Use `work-left` for termination or a structurally bounded driver with an explicit incomplete result. Check whether constructing the bound forces the tree before the first chunk. Prefer proof-only use of the measure. Record limitations if demand remains unknown.

Prove prefix agreement at voluntary stop and exact ordered answers and status on completion, including duplicate values. Demonstrate an adaptive policy that changes quota after an empty chunk. Include a failing prefix, a cut with work pending, termination on the last transition, an attempted zero-progress loop and replay of an old state outside the interface. State what the proof cannot promise about repeated runs or discarded external output. Do not reconstruct the general CA13C trace library.

## CA14C

**Which fixed Boolean draw programs admit a model-counting interpretation?** Define a small private syntax with distinct ordered keys, each drawn exactly once before a conjunction of Boolean equalities and disequalities. Translate to Runtime trees and independently interpret total valuations in false-first order. Start with empty decisions. Prove a bijection between successful labelled paths and satisfying valuations at sufficient fuel. Strengthen to ordered agreement or identify precisely what more is needed.

Show what happens at one unit less fuel, zero variables, contradictory guards and projection onto a proper subset. Preserve multiplicity by summing over extensions of a visible tuple. Check a dropped unused draw, repeated key and duplicated branch as counterexamples to dropping the hypotheses. No solver or hidden dependence on CA13H. Deliver an explicit contract a later solver would need to instantiate.

## CA14D

**Two bounded draws of equal denomination.** Work from landed CA11H draw charges and CA12D's reference pattern. Define a private x+y=t model, x ≤ b and y ≤ c. Derive its feasible interval in increasing y. Show that price is constant on its positive interior and examine the endpoints separately. Construct a constant-number-of-arithmetic-operations answer for the affordable subset and count without enumeration. Specify empty, singleton, full interval and separated endpoints without double-counting t=0 or coincident endpoints.

Prove expansion agrees with an independent bounded reference at every fuel, including order, and state the exhaustion rule for that actual draw tree. Check b=c=t=2 at fuels 2, 3 and 4, asymmetric bounds, impossible totals and zero bounds. Exhibit failure of stopping at the first unaffordable point. Distinguish operation counts from bit complexity. No appeal to CA13D's threshold code.

## CA14E

**Check a pair binder beneath a live outer binder.** Use [CA12G](reports/REPORT-CA12G.md) locally and the independent-source discipline of CA12H. Write a guard consuming a pair of draws inside a scope whose outer value has the same type as the fields. Fix the intended indices and meaning by hand. Check both field positions, a reference beyond the two new bindings and a repeated field. Compare with a second guard demanding only the constructor.

Prove the local correspondence with final decisions for the chosen fragment. Test unequal values, swapped fields, an unshifted outer variable, a failing pair versus a constructed pair with failing fields, and an ignored choice. Identify which tests separate shared from fresh draws. State the missing narrowing obligation. Do not extend Exp, alter the generator or remove the shared refusal.

## CA14F

**Can a client select a payment by rank with its original occurrence evidence?** Use landed [CA12D](reports/REPORT-CA12D.md) and CA11H. Start with the full feasible interval for x+2y=t. Given a zero-based rank in that interval, compute its pair and exact charge directly. Prove correspondence to that position in the unfiltered reference, and that the same occurrence survives a supplied budget exactly when affordable. Keep rank before filtering distinct from position after filtering unless a theorem connects them.

Return distinct evidence for out of range and above budget. Check endpoints, zero, a tie, an impossible total and a cut with a complete payment list. Specify which order and occurrence labels survive projection to a constant visible answer. No new threshold solver. Keep the result about the landed reference until a generated-code bridge is proved independently.
