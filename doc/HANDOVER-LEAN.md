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

[Lean review after #692](REVIEW-LEAN-AFTER-692.md) · [Sixteen briefs](TASK-LEAN-AFTER-692.md) · [Inspected main at #698](https://github.com/trbarbour/cleap/tree/7377f5361e2c0a1999990e0e43848f3728609883)

**Twelve independent starts** on the inspected main. Prioritise M56, M57, M60, REP39, REP41 and REP43. Keep M47, M50 and M54 with their owners. They had no visible study PR at this cut. The [review table](REVIEW-LEAN-AFTER-692.md#evidence-and-status) records exact heads of eleven open studies. Check final diffs, CI and batch membership. Do not assume any proposed changes have landed.

| Work | Question to carry forward |
| --- | --- |
| M56–58 | Can input proofs, bit limits and sparse triple objectives improve bounded search without losing earlier claims? M46's full-table shortcut is specific to append-only facts. M51 can replace a dominated row even at capacity. |
| M59–62 | Check exhaustive-failure caching, redundant congruences, partial residue coverage and point routing. Preserve original coordinates, witness and order contracts. M55 favours trying original rows for exclusion first. |
| REP39–41 | Make unread results explicit, distinguish fresh calls from sharing and count only active fields of nested finite values. Assignment counts and histories differ. |
| REP42–43 | Separate repeated evaluation from repeated use. Test adaptive clients under a fixed observation. REP38's proposed unique minimum of 84 concerns a family of 108 orders only. |
| Four conditional studies | M63 waits for M46 and M51, M64 for M52 and M53, REP44 for REP35 and REP36, REP45 for REP38. Pin a new landed base per combination. |

**Tim's next decision.** The reviewer recommends M48 option A for supplied derivations under existing guard and value roots, after landing and compatibility checks. This broadens permitted evidence. No adoption is authorised here. Keep automated table search, new solver defaults and public commands separate. Recheck M33's measurement programs as well as the library.

M39 and M43 report texts matched the previous review. REP33 (#693) adds bounded corroboration of REP32. I43 (#695) landed build-time generation of three lists. Keep individual entries and never restore generated lists to Git. [Integration log §3.21](integration/merge-log.md) (#696) records the standing batch decision. Check actual post-I43 Lean throughput before attributing improvement. Leave I38 and CI repairs with their owners.

## Parallel work and landing

Tim wants ample independent work while CI runs. Claude chooses concurrency according to capacity. Give each study a fixed landed basis, separate worktree and outputs, disjoint paths, explicit acceptance tests and adverse controls. No pending or sibling result supplies a premise or benchmark baseline. Coordinate exclusive timings and shared registration. Preserve existing assignments and repairs.

When authorised to merge, follow [the single integration queue](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Refresh only the selected landing. Check the exact head and current base again after CI, including the short documentation verdict. Confirm the merge and files on `main`. Never treat a past merge instruction as blanket permission for future implementation or policy changes.
