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
- **[Curie's Principle](ARCHITECTURE.md#curies-principle).** Check symmetry on the whole observable answer relation. Identify any extra convention that selects one witness. Check preservation of models separately, including both signs and directions for integer bounds.
- **Operational claims.** Distinguish valuations, values, witnesses, derivations, multiplicities and enumeration order. Preserve demand and sharing. A resource stop is inconclusive. A search heuristic may propose evidence. Check it on the original request. Do not infer completeness from successful examples or runtime sharing from equality of results.
- **Design discipline.** Tim prefers precise sorts, explicit preconditions, the weakest sufficient assumptions and stable interfaces that limit rebuilds and proof churn. Apply these standards retrospectively. Convenience alone does not justify an exception. Reconsider earlier advice when evidence changes.

## Review checkpoint

[Lean review after #726](REVIEW-LEAN-AFTER-726.md) · [Sixteen briefs](TASK-LEAN-AFTER-726.md) · [Inspected main at #746](https://github.com/trbarbour/cleap/tree/cf83846ae29528ce7e2e739ab03a8aba67974fe8)

**Twelve independent starts** from this revision. Prioritise M65, M66, M69, REP46, REP48 and REP49. Preserve outstanding owners, including M50, M56, M58 and M62. The [review table](REVIEW-LEAN-AFTER-726.md#evidence-and-status) pins eleven open reports. Check their final changes and CI before relying on them.

- #739 landed REP37, M55, M53 and REP38. #746 landed REP36, REP35, M46 and M51. The earlier M63, REP44 and REP45 have their named inputs. M64 still needs M52. At inspection M48, M49 and M52 remained open. Keep REP45's original restricted five-field comparison.
- **M65–71.** Test actual Meta reading with whole-reply equality. M47's interpreter can terminate Lean and its fallback rule failed. Keep normal limits. Bound sums before allocation, distinguish a bounded miss from impossibility, and test projection reuse and witness contracts. M57 covers one simplex step only.
- **REP46–50.** REP43 changes the test universe. Its 18 tests for three fields and 57 for four use complete tails. Earlier minima of 23 and 84 were within narrower families. The [five-field candidate](REVIEW-LEAN-AFTER-726.md#a-candidate-that-can-be-checked-independently) has 226 tests by independent computation. REP46 must check it in Lean. Tightness for a sufficient criterion alone does not establish unrestricted minimality. REP47 owns four-field necessity. Also study patterns, different environments under repeated use and intervals for incomplete counts.
- **Conditional work.** M72 waits for M47, M73 for M60 and M61, REP51 for REP41, REP52 for REP42. Record a fresh landed base for each.

**Tim's decision remains open.** Recommend M48 option A under existing guard and value roots if they authorise claims. It broadens accepted evidence. Recheck compatibility, including the M33 tools. No automatic search, reader or policy change is approved by this review. I43 generates the three lists at build time. Preserve the audit inputs and live integration owners. Two four-member Lean batches show feasibility. Assess throughput over a longer interval.

## Parallel work and landing

Tim wants ample independent work while CI runs. Claude chooses concurrency according to capacity. Give each study a fixed landed basis, separate worktree and outputs, disjoint paths, explicit acceptance tests and adverse controls. No pending or sibling result supplies a premise or benchmark baseline. Coordinate exclusive timings and shared registration. Preserve existing assignments and repairs.

When authorised to merge, follow [the single integration queue](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Refresh only the selected landing. Check the exact head and current base again after CI, including the short documentation verdict. Confirm the merge and files on `main`. Never treat a past merge instruction as blanket permission for future implementation or policy changes.

