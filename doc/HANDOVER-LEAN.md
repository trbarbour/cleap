# Lean architecture and implementation review handover

Use this page to resume independent review of CLeaP in `trbarbour/cleap`. **Update it in every Lean review PR**, even if no new tasks are assigned. Keep the standing guidance short and replace the checkpoint as work advances. The linked reviews preserve the history.

## Current checkpoint after #867

[Review](REVIEW-LEAN-AFTER-867.md) · [Twenty-one briefs](TASK-LEAN-AFTER-867.md) · [Main at #926](https://github.com/trbarbour/cleap/tree/a5558f9c4fc1f028983c2952829f9404ea8a0f84)

**Start here.** This checkpoint supersedes the older dispatches below, including the one in [#867](https://github.com/trbarbour/cleap/pull/867), still open at inspection. Preserve that PR's historical work, #808 on Curie's Principle, concurrent Agda pointers and M82's owner. Claude merges the review. Recheck the [twelve pending heads](REVIEW-LEAN-AFTER-867.md#evidence-and-status) and final integrated CI. #921 and #922 did not land. REP62 was still separate.

**Fourteen independent starts** from #926. Prioritise M95, M96, M98, REP71, REP72 and REP75. M102–105 and REP78–80 wait on the named inputs. Use local ownership checks and exclusive timing slots.

- **Authority.** [Tim approved M48 option A](DECISION-M48.md) for supplied exact integer bound tightening. Keep totality, claim permissions and existing automatic search. Binary checking of found numbers landed in #824. #913 records Tim's choice of M81 whole-reply confirmation. M84 integration and M91 numeral evidence remain trials. The manual I38 stage and eight-member queue policy have landed.
- **Search.** Prioritise M87's missing size argument. With table checks, M92 favours common 256 for trials. Keep the extra cut bit distinct. M93 rules out unconditional first-refusal stopping. M94 permits reuse for idle updates. A method's failure is no contradiction.
- **Semantics.** REP65 preserves symmetry via classes. REP67 still requires agreement evidence. REP69 needs a correct world even for zero waiting mass. REP66 separates agreement from tree observations. REP70's ten is among fifteen probes only.
- **Fixed orders.** REP68 settles 1,099 at six fields and 6,396 as a lower bound at seven. Join REP61/62 and REP63 for the expected 6,397–6,440 interval. The [one-extra-tail reduction](NOTE-ONE-EXTRA-TAIL.md) leaves the empty-surplus case open. Do not assume increasing pairs there.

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

[Review after #754](REVIEW-LEAN-AFTER-754.md) · [Eighteen briefs](TASK-LEAN-AFTER-754.md) · [Inspected main at #766](https://github.com/trbarbour/cleap/tree/ebae456899639f7dd39a180768dd92b1036548c9)

**Tim approved M48 option A on 26 December 2026.** The existing entries authorise claims. Allow supplied derivations using exact integer bound tightening. Keep totality for value exclusions. No automatic discovery. Preserve [#809](https://github.com/trbarbour/cleap/pull/809) for the record and [#783](https://github.com/trbarbour/cleap/pull/783) for implementation. Preserve [#808](https://github.com/trbarbour/cleap/pull/808) on Curie's Principle. Check symmetry of the answer relation separately from preservation of models.

**Twelve independent starts.** Prioritise M74–76 and REP53–55. Keep M68, M70, M72 and M73 with existing owners. M72 and M73 now have their inputs. M81–83 and REP58–60 require landed inputs listed in the briefs. Recheck the [pending heads](REVIEW-LEAN-AFTER-754.md#evidence-and-status), including final CI and batch membership.

- Hold M65 reader adoption pending regression and observable equality checks. Measure M67's smaller case search directly. M50 supports a binary checking trial. M63 and M66 cover separate resources. Treat reconstructed hidden numbers as examples unless determined by visible inputs.
- REP46 proves 226 tests sufficient for five fields. REP45's 397 is minimal within a narrower family. Check REP47 for four-field necessity. The [six-field candidate](NOTE-REP53.md) gives 1,099 by computation only. REP60 should check the different-environment counterexample. Waiting mass, nonempty paths and witnesses require distinct evidence.
- Keep the integration changes in #805 and #806 with their owners. Claude merges this review. Follow current queue rules.

<details>
<summary>Historical checkpoint at #746, superseded by the decisions and assignments above</summary>


[Lean review after #726](REVIEW-LEAN-AFTER-726.md) · [Sixteen briefs](TASK-LEAN-AFTER-726.md) · [Inspected main at #746](https://github.com/trbarbour/cleap/tree/cf83846ae29528ce7e2e739ab03a8aba67974fe8)

**Twelve independent starts** from this revision. Prioritise M65, M66, M69, REP46, REP48 and REP49. Preserve outstanding owners, including M50, M56, M58 and M62. The [review table](REVIEW-LEAN-AFTER-726.md#evidence-and-status) pins eleven open reports. Check their final changes and CI before relying on them.

- #739 landed REP37, M55, M53 and REP38. #746 landed REP36, REP35, M46 and M51. The earlier M63, REP44 and REP45 have their named inputs. M64 still needs M52. At inspection M48, M49 and M52 remained open. Keep REP45's original restricted five-field comparison.
- **M65–71.** Test actual Meta reading with whole-reply equality. M47's interpreter can terminate Lean and its fallback rule failed. Keep normal limits. Bound sums before allocation, distinguish a bounded miss from impossibility, and test projection reuse and witness contracts. M57 covers one simplex step only.
- **REP46–50.** REP43 changes the test universe. Its 18 tests for three fields and 57 for four use complete tails. Earlier minima of 23 and 84 were within narrower families. The [five-field candidate](REVIEW-LEAN-AFTER-726.md#a-candidate-that-can-be-checked-independently) has 226 tests by independent computation. REP46 must check it in Lean. Tightness for a sufficient criterion alone does not establish unrestricted minimality. REP47 owns four-field necessity. Also study patterns, different environments under repeated use and intervals for incomplete counts.
- **Conditional work.** M72 waits for M47, M73 for M60 and M61, REP51 for REP41, REP52 for REP42. Record a fresh landed base for each.

**[Tim approved M48 option A](DECISION-M48.md) on 26 December 2026.** Accept supplied derivations using exact integer bound tightening under the existing `guardsClash` and `valueClash` permissions. Keep totality for value exclusions. Automatic discovery remains deferred. Track implementation and M33 compatibility in [#783](https://github.com/trbarbour/cleap/pull/783).

I43 generates the three lists at build time. Preserve the audit inputs and live integration owners. Two four-member Lean batches show feasibility. Assess throughput over a longer interval.

</details>

## Parallel work and landing

Tim wants ample independent work while CI runs. Claude chooses concurrency according to capacity. Give each study a fixed landed basis, separate worktree and outputs, disjoint paths, explicit acceptance tests and adverse controls. No pending or sibling result supplies a premise or benchmark baseline. Coordinate exclusive timings and shared registration. Preserve existing assignments and repairs.

When authorised to merge, follow [the single integration queue](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Refresh only the selected landing. Check the exact head and current base again after CI, including the short documentation verdict. Confirm the merge and files on `main`. Never treat a past merge instruction as blanket permission for future implementation or policy changes.
