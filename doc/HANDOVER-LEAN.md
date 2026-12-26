# Lean architecture and implementation review handover

Use this page to resume independent review of CLeaP in `trbarbour/cleap`. **Update it in every Lean review PR**, even if no new tasks are assigned. Keep the standing guidance short and replace the checkpoint as work advances. The linked reviews preserve the history.

## Starting a fresh conversation

> Resume the independent Lean review of trbarbour/cleap. Read doc/HANDOVER-LEAN.md on main. Check what has landed since its checkpoint and whether a review PR is already in progress.

1. Record the current `main` SHA. Read [STREAMS](STREAMS.md), its current Lean brief and [CLAUDE.md](../CLAUDE.md). Check open and recently merged PRs, including batch membership. If the previous session ended during a PR, inspect that branch, its checks and the landed files before doing anything twice.
2. Compare each new [report](reports/) and [trace](trace/) with the assignment, actual theorem hypotheses, executable code, controls and CI evidence. Check the exact heads of pending studies. A closed PR may have landed inside a batch. Local assignments can exist without a PR.
3. When Tim requests a review, explain what changed, what remains unproved and which proposals to accept, restrict or defer. Give reasons, a counterexample where useful and evidence that would change the recommendation. Distinguish proof, finite test, measurement, simulation and conjecture. Say what you independently reran.
4. Put the review and any new briefs in Markdown. Update the Lean dispatch pointers and this page in the **same PR**. Record the inspected revision, latest review and brief, decisions and their authority, unresolved questions, pending heads and owners to preserve. Check links and preserve other streams' concurrent edits. Give Tim a concise summary with links and decisions still needed.

## Purpose and responsibilities

[“CLeaP adds CLP to Lean”](../README.md) means constraint logic programming. The project also provides Curry-style functional logic programming. The aim is a conservative definitional extension with usable executable search and machine-checked claims about what the source program means and what the search found.

Tim sets direction and decides production adoption, public contracts, solver defaults, foundational guarantees, toolchain changes and external communication. Claude Code coordinates and implements. This stream provides independent mathematical and architectural review and prepares work for Claude. Lean is the production host. Keep [Cubical Agda](HANDOVER-AGDA.md) feasibility and [foundations and upstream](NOTE-WF-UPSTREAM.md) in their own discussions. Bring relevant lessons back to Lean. Leave upstream drafts unsent unless Tim authorises contact.

## Standing principles

- **Constructivity.** Read L13 and D29 in [DESIGN](DESIGN.md). Keep Lean 4.36.0. No reliance on `Classical.choice`, opening `Classical`, proof holes or new audit exceptions. Generated computation must be axiom-free up to the specified rigid boundary. Supply consumed witnesses, decisions and bounds as executable data in `Type`. Correctness proofs may use at most `propext` and `Quot.sound`, respecting stricter local limits. Check actual transitive dependencies, including helpers, instances and rigid callees.
- **Foundations.** Tim supports removing problematic proof-dependent kernel reduction. The 4.37 well-founded recursion change raised a distinct choice dependency. A mathematical interpretation and the dependencies of the build are separate claims. Keep the pin and empty exception list. Consult [I17D review](REVIEW-I17D.md) and [I17E](reports/REPORT-I17E.md) before revisiting a port or replay checker.
- **Semantics and representation.** Follow [ARCHITECTURE](ARCHITECTURE.md), especially §§1–6 and 9–12. Define the source meaning, client observations and allowed maps before choosing a representation. State the universal property, including uniqueness at the intended equality, when calling a conversion canonical. Use explicit executable maps and prove which observations they preserve. The [Cubical pilot](REVIEW-CA7-CU0.md) informed this separation. See also [Yoneda and observable behaviour](NOTE-YONEDA.md).
- **Operational claims.** Distinguish valuations, values, witnesses, derivations, multiplicities and enumeration order. Preserve demand and sharing. A resource stop is inconclusive. A search heuristic may propose evidence. Check it on the original request. Do not infer completeness from successful examples or runtime sharing from equality of results.
- **Design discipline.** Tim prefers precise sorts, explicit preconditions, the weakest sufficient assumptions and stable interfaces that limit rebuilds and proof churn. Apply these standards retrospectively. Convenience alone does not justify an exception. Reconsider earlier advice when evidence changes.

## Review checkpoint

Latest Lean review [#692](https://github.com/trbarbour/cleap/pull/692) · [Review](REVIEW-LEAN-AFTER-654.md) · [Fourteen briefs](TASK-LEAN-AFTER-654.md) · [Main checked for this handover at #694](https://github.com/trbarbour/cleap/tree/b271ea46354289a6ed5a77db227f3c08cf0e56d2)

The studies use the [fixed tree at #675](https://github.com/trbarbour/cleap/tree/790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54). The later handover checkpoint does not move that baseline. All fourteen can start independently. Priorities are M46, M47, M48, M53, REP35 and REP38. Check actual ownership before dispatch. These are investigations. Tim has not adopted a new solver or command through #692.

| Work | Current evidence and next decision |
| --- | --- |
| M46–48 | [M39](reports/REPORT-M39.md) and [M45](reports/REPORT-M45.md) expose eager allocation up to the largest coefficient, including derived rows. Bound it before allocation. Test execution with kernel confirmation. [M38](reports/REPORT-M38.md) option A, supplied derivations, is the recommended first adoption candidate. Defer automatic table rules. Trying M30 after an eligible miss preserves previous successful replies. Trying it first can change the witness. |
| M49–51 | [M40](reports/REPORT-M40.md) finds points and [M41](reports/REPORT-M41.md) recovers the eleven original exclusions with straight derivations. Keep split trees private. Measure boxes followed by a dive, large-numeral replay and fact eviction with intact proof references. |
| M52–55 | [M42](reports/REPORT-M42.md), [M43](reports/REPORT-M43.md) and [M44](reports/REPORT-M44.md) motivate primitive rows, mixed-column chains, redundancy proofs and shared residue exclusions. Stop a row-only chain at an unsupported congruence. One point suffices for existence. Exclusion requires coverage. |
| REP35–37 | [REP31](reports/REPORT-REP31.md) relates source counts to shares for a finite fragment. Prove label freshness and sufficient node budgets separately. Account for inactive fields of finite constructors. |
| REP38 | [REP32](reports/REPORT-REP32.md) proves 23 orders suffice and are least among subsets of the three-field family of 26. Keep the 26-test executable procedure. Which of 92 remaining four-field tests are necessary? [REP34](reports/REPORT-REP34.md) supports deferring a five-observation command until a client needs it. |

Since the review cut, M43 (#687) and M39 (#688) merged. Compare final versions with the previously reviewed heads before relying on changes. REP33 was retired after REP32. [#693](https://github.com/trbarbour/cleap/pull/693) reports an already performed bounded search. Preserve useful controls without reassigning it.

**Integration.** #686 added download limits and #690 made batching a standing option. Tim prefers generating derived files at build time. [I43 #695](https://github.com/trbarbour/cleap/pull/695) pursues that direction, superseding the earlier plan to reconcile committed lists. Check its status and the [integration log update #696](https://github.com/trbarbour/cleap/pull/696) before advising on throughput. Open heads at the checkpoint were #693 (`71601a269c`), #695 (`507ada3b43`) and #696 (`acb3c4f8bb`). Leave [I38](reports/REPORT-I38.md) with its owner and check rollout evidence separately from green CI.

## Parallel work and landing

Tim wants ample independent work while CI runs. Claude chooses concurrency according to capacity. Give each study a fixed landed basis, separate worktree and outputs, disjoint paths, explicit acceptance tests and adverse controls. No pending or sibling result supplies a premise or benchmark baseline. Coordinate exclusive timings and shared registration. Preserve existing assignments and repairs.

When authorised to merge, follow [the single integration queue](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Refresh only the selected landing. Check the exact head and current base again after CI, including the short documentation verdict. Confirm the merge and files on `main`. Never treat a past merge instruction as blanket permission for future implementation or policy changes.
