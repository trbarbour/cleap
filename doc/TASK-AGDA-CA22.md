# CA22 and CAF9 — search clients and audit evidence

[Review](REVIEW-AGDA-CA21.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Fourteen independent starts.** CA22A–L and CAF9A–B use the same [#746 tree](https://github.com/trbarbour/cleap/tree/cf83846ae29528ce7e2e739ab03a8aba67974fe8) at `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. Read this brief separately. Prefer CAF9A, A, B, D, E, G, J and K. Claude chooses concurrency according to capacity. Check local ownership first. Preserve open CA20, CA21 and CAF8 work and the individual landing of CA20G. The [four later studies](#after-landing) have explicit prerequisites.

One owner, worktree and build directory per code. For CA22A own only `agda/clients/CA22A/`, `agda/test/refused/CA22A/`, `agda/ca22a/`, `agda/caf3/inventory/CA22A.tsv`, `doc/reports/REPORT-CA22A.md` and `doc/trace/CA22A.md`. Substitute the code throughout. CAF9A and B own only `agda/caf9a/` and `agda/caf9b/` respectively, plus their own reports and traces. Keep fixtures outside the tracked Agda sources by generating them in disposable copies. No shared edits to APIs, prior studies, generator, inventory policy, CI, pin or coordinator files.

No starting task imports a pending result or takes its expected answers, cost or correctness from one. No CA22 or CAF9 task depends on a sibling. Where an open study seems to overlap, compare deliverables before assigning. Stagger full checks, reserve exclusive timing slots and coordinate across streams. Use the [current queue](../CLAUDE.md#pull-request-integration) and [checks](CHECKS.md). Rerun affected clients on selection and keep the original measurements tied to their source.

## Acceptance


- Connect the claim to the named landed definitions. State the quantified observer and hypotheses. Include a smallest separating case, a faulty variant that the check detects and a passing neighbour. If a conjecture fails, check the counterexample, prove the useful restriction and identify what remains open.
- Follow the [two-class audit](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No holes, postulates, unchecked recursion or provisional imports in audited code. Keep Strict in declared support. Inspect each proposed inventory role from `python3 agda/caf3/gate.py propose`. Run `agda/caf2/run.sh roots` on new core roots relative to agda. Verify discovery and expected diagnostics including `-- expect:` for refusal tests.
- Run focused tests then `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh` on clean tracked sources and check the trace. Report commands, results, trusted inputs and checks left to CI. Distinguish proofs, finite tests, compiler observations and timing.
- For compiled studies demand the actual output, compare to an independent oracle, inspect generated calls and count inner work under matched forcing. Measure separately with normal optimisation, interleaved fresh runs after warm-up, seven rounds where practical. Report setup, allocations, live data method, medians, spread, raw samples, flags and timeouts. Avoid performance gates.


For audit studies keep the live gate unchanged and test on fresh copies. For the later studies substitute their actual landed base in the command. Review any new primitive declaration or builtin binding explicitly during the audit investigation.

## CAF9A

**Enforce the class boundary in a disposable gate.** On the pinned collector and gate reproduce direct declaration of primForce in a safe core module. Prototype rejecting new primitive declarations and builtin bindings throughout audited project modules in both classes, leaving approved builtin imports unchanged. Prefer compiler evidence. Document what the pinned interface exposes, including declarations generated or hidden behind other modules. Show where the check belongs and how it identifies the declaring module.

Test root and transitive cases, private declarations, multiple declarations, legal formatting variants, comments and strings, a forbidden core import and legal support use. Distinguish rejection by Agda from detection by the candidate gate. Run the old controls and the full inventory. Submit the narrowest policy and migration proposal for Tim, with no adoption.

## CAF9B

**Identify what simultaneous import checks.** Use the current CAF2 collector and CAF3 gate on disposable fixtures. Independently compare one joint import with two isolated collections and combination of their module facts. Demonstrate the duplicate builtin case and a valid pair of different bindings. Inspect the pinned import checks for other global conditions. Test shared dependencies, different import orders and an empty partition.

Catalogue which facts are local, which can be reconstructed and which require a joint check. Prototype a final joint import using freshly built evidence if feasible. Count work, identify the exact trust placed in interfaces and refuse stale or incomplete evidence. Do not depend on CAF8 or a declaration ban.

## CA22A

**Restart without retaining the old page.** From CA20J and CA11J.Rounds derive a private list-store replay that advances T transitions and keeps only the session. Prove equality to the session projection of restored histories and equality of every subsequent reply. Keep externally checked numbers outside this trusted path.

Measure a large delivered prefix, a failure gap and many equal values. Compare with projecting the ordinary replay under identical continuation demand. Inspect whether laziness already eliminates the list. Report allocations and maximum residency and detect a replay that emits the prefix again.

## CA22B

**Make the checkpoint header executable.** For a small closed family of actual generated queries, implement a first-order mark carrying query tag, inputs, order and transition version, first limit and T. Give an unambiguous encoding, inverse on canonical inputs and refusal of malformed, trailing or mismatched data before search. Link accepted T to CA20J.resume. Use an explicit caller-selected query to check identity.

Test swapped bounds with the same answer count, coincident empty outputs, wrong version, zero, last and one past. Show that another in-range T for the same query can still be accepted. Distinguish range, identity and provenance. No shared format decision.

## CA22C

**Which checkpoints can a limited observer distinguish?** Use CA20J.Remaining and Checkpoint. For a fixed tree and public start characterise equivalence when a caller may observe only exhaustion after continuations spending at most q requested transitions in total. Try truncating remaining work at q + 1. Prove the exact criterion or show where answer demand stops a probe early. Distinguish arbitrary probe histories from the single full-demand probe.

Include q = 0, a final failure, a gap and an early success. Contrast with a caller who sees the next answer too. Keep the original exact restoration contract unchanged.

## CA22D

**Account for a partly paid block.** Relate CA20D.Account to CA20C.Ends on CA19B plans. Give each wait its actual set of halted completions. Prove that these sets partition the halted assignments under coverage, and relate their total weight to the flat table without enumerating unpaid descendants. Drop preset steps when translating routes and account for paid keys inside blocks.

Implement an executable weighted CA20D.waiting fold and count visits on a depth family. Test a repeated preset, two distinct paid bits inside a larger block, and an unsatisfiable guard. Exhibit one wait representing several halted ends. This concerns the compressed plan account, distinct from CA21H's tree resumption.

## CA22E

**Read only a prefix of a shared plan.** Extend CA20B privately with a quota on emitted answers. Return the prefix and an explicit reason for stopping. Prove equality to take k of runtime answers. When claiming completeness, justify the remaining status separately. Preserve repeated values and solver order. Account for any materialised block even on early termination.

Use zero quota, a success followed by a cut, a fully failing right side and an expensive unreachable sibling. Count solver calls, forced blocks and inspected rows. Refute the inference from a filled page to exhaustion.

## CA22F

**Order only the successful rows.** On CA20C's covered finite plans derive a structural criterion for the successful completion list to be lexicographic after filtering failures and halts. Try checking adjacent nonempty subtrees via their extreme successful rows. Prove soundness and completeness against the filtered list, without constructing all its assignments.

Include an inverted split hidden by a failing side, an empty middle branch, an earlier unused key and a constant returned value. Separate ordering full rows from ordering values. Report the cost of computing extrema.

## CA22G

**Select the kth success.** Use CA20C.Ends and the landed CA18D.Word.need. Define success weights and select an assignment, occurrence and result in the successful subsequence of by-path. Prove list indexing, exact out-of-range refusal and an inverse for successful rows under coverage. No CA21 selector or count is required.

Test unequal branch counts, zero winning rows, aliases, stops and two equal answers with different positions. Break a selector that assumes equal half sizes. Measure first and late selection with many unused requested keys.

## CA22H

**Maintain the number of open requested keys.** Compile a requested word and presets to an indexed representation of the still-open distinct keys. Prove agreement with CA18D.Word.need initially and after each consistent draw, including repeated, preset and unrequested keys. Demonstrate its use computing weights on CA20C routes. Preserve first occurrence if exposing an enumeration.

Compare full recomputation with updating the index. Include construction, allocation and decisions under branch rollback. Detect accidental leakage between siblings. Test long identifiers, a wide word with few distinct keys and an all-distinct control.

## CA22I

**Compute how many assignments can still win.** For a covered CA20C tree give bounds on the eventual number of successful rows at a cut. Prove the basic interval from won and halted weights, then tighten it for fixed guarded CA19B blocks by checking residual feasibility. Keep runtime status unchanged even if all waiting rows are known to lose.

Show bounds nested under increasing fuel or isolate why the chosen approximation fails. Test an impossible unpaid block, a tautology, mixed fates and repeated keys. Count solver cost and demonstrate when refining the bound costs more than continuing.

## CA22J

**Use a priced product inside a continuation.** Start from CA20L.traces-right and the actual CA13I traces. Compose an independent pair with a third search that can depend on both results and reread their keys. Prove equality to the ordinary bound tree's ordered outcome for arbitrary starting fuel and decisions. Show exactly which decisions and spare fuel must be threaded.

Test a continuation with failure, a repeated key, unequal remaining budgets and a cut from a failed path. Detect giving every continuation the original budget. Measure full and early demand on a small generated example.

## CA22K

**Share the right search under a weaker condition.** Generalise CA20L's separate-key product to overlap that is already decided by the incoming store. Prove the sufficient agreement condition for every left success and implement a conservative test with an ordinary fallback. Retain order, multiplicity, failure price and trace decisions.

Test one preset shared key, the same key open, a conflicting branch that never succeeds and an unrelated caller decision. Count inspection overhead. Do not claim a fixed right tree for a value-dependent bind.

## CA22L

**Make skipped-work evidence cheaper.** For CA20F's supported sums, compute the open support cost incrementally under decisions. Prove agreement with the actual skipped-subtree test and equality of the entire quick observation, including unknown reasons. Keep solver support and the cost of work after a successful guard distinct. This is a status calculation, independent of CA21L's initial gathering.

Use unused and carried draws, repeated keys, a refuted root, partial fuel and fallback. Count decision comparisons, retained state and forced reports against CA20F. Reject charging every path by the sum alone.

## After landing

Start each item only when the coordinator verifies the named studies on main, including exact batch members and any changes since review. Record a single landed SHA for that item. Reconcile revisions against the report and run the original controls before composing. Leave blocked items unassigned. No task changes the shared implementation.

### CA22M

After **CA21A, B, C and D**, build the counted restart client on both stores. Check external numbers in bounded calls, allow a store switch at restart, and prove equality of following pages and origin positions. Show the difference between an exhausted replay and an invalid overrun. Test all four store pairs, process restart, duplicate results and one-call versus interrupted validation. Count transitions in the compiled caller.

### CA22N

After **CA21N**, feed its actual source certificate to CA20L's product using remaining budgets. Derive the bridge between the separation predicates. Keep the environment evidence for open terms and an ordinary fallback. Test loose, a shared argument and a dependent draw. Compare fixed-limit and remaining-limit execution and measure certificate overhead.

### CA22O

After **CA21K and L**, combine single report construction and indexed gathering with CA20F's sum support. Prove the selected observation against CA20F, without presuming CA19F and CA20F report identical knowledge. Compare gathering and solver indexing separately and together for joint demand. Test hinted and ordinary routes, weak guards, small inputs and a deliberately duplicated report.

### CA22P

After **CA20M and CA21O**, connect the fee client's outcome to the generated source certificate and fee arithmetic at the exact scope of each theorem. Prove the ordered list at sufficient fuel and direct status at all fuels. Test both sides of the price, a fee above the target, repeated y and a partial guard that needs fallback. Measure partial and full consumption without extrapolating from change.
