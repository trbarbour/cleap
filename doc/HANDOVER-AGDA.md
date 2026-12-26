# Cubical Agda review handover

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Starting a fresh conversation

> Resume independent Cubical Agda review in trbarbour/cleap. Read doc/HANDOVER-AGDA.md on main, check what has landed since its checkpoint and identify any review PR already in progress.

1. Record the current `main` SHA. Read the top table of [STREAMS](STREAMS.md), its linked CA plan and [coordinator instructions](../CLAUDE.md). Follow the current brief if it supersedes this checkpoint.
2. Check open PRs, recent merges and batch membership. A closed study may have landed inside a batch. Verify the exact member head and files on the landed tree. Check for an existing review branch before drafting another. GitHub cannot tell you every local assignment.
3. Compare each new [report](reports/) and [trace](trace/) with its brief, Agda declarations, executable entry point and relevant checks. Separate what is proved, tested, measured or conjectured. State what you reran. Identify missing hypotheses, give small counterexamples and say which proposals to accept, restrict or defer.
4. When Tim requests another round, put the review and actionable briefs in Markdown. Update the CA pointers in the coordinator documents and refresh the checkpoint below in the same PR. Preserve concurrent edits from the other streams. Give Tim a concise answer with links and any outstanding decisions.

## Standing decisions

- **Host and computation.** Investigate whether CLeaP could be developed for production on Agda. Lean remains the production host. Keep constructive proofs, executable definitions, explicit conversion maps and their certificates in the Cubical-compatible core. Full and erased Cubical experiments remain provisional. The [CA7 and CU0 review](REVIEW-CA7-CU0.md) and [CA8 report](reports/REPORT-CA8.md) explain why the compiled client can use a certificate without computing univalent transport. Reopen compiler work for a concrete unmet need.
- **Trust boundary.** Apply the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness) throughout the import graph. Both use safe Cubical-compatible checking with fatal warnings. Verified core imports only core project modules. Only executable support may use `Agda.Builtin.Strict` under the approved policy. Keep foreign I/O, provisional experiments and adverse fixtures outside both classes. Check the role and dependency closure of each new module.
- **Observable behaviour.** Keep strict depth-first search as the reference. Specify the observer before changing a representation. For an ordered reader check order, multiplicity, initial decisions, fuel and cut versus exhaustion. For a resumable reader also check subsequent requests. Two paths returning the same value can have different origins. One path leaving a bit open can have two satisfying completions. See [CA13H](NOTE-CA13H.md) and [changing a representation](ARCHITECTURE.md#changing-a-representation).
- **Decisions reserved to Tim.** Bring back proposed production adoption, host or pin changes, changes to guarantees or audit policy, and external communication. Leave upstream drafts unsent. Keep Lean and foundations moving independently.

## Checkpoint at the [CA20 review](REVIEW-AGDA-CA20.md)

The [#708 baseline](https://github.com/trbarbour/cleap/tree/c48309a1e6ad5744a1ea54d5d133a3edde6903cf) includes CA20C/E and I/J/K. The [CA21 briefs](TASK-AGDA-CA21.md#dispatch) release fifteen independent studies from that exact tree. Use the current queue to determine ownership. The [previous review](REVIEW-AGDA-AFTER-653.md) explains the CA19 results behind the generated clients.

- **First priority** is a counted, restartable client. CA20I counts list transitions, J proves a minimal mark for future status observations and K proves portability for the older mark. Check the smaller mark on both stores before considering a shared operation. Changing transition semantics can invalidate a persisted mark.
- **Answer operations** build on C's partition by fate and E's weighted tagged count. Keep total assignment order, path order, private multiplicity and distinct visible results separate.
- **Revisit provisional work.** The review covers A/B/D/F/G/H/L/M at named PR heads. Check final revisions, especially compiled sharing controls and any measurements affected by the two repairs. CA20M covers the generated fee tree. CA21O addresses source semantics independently. Seek the outstanding CAF8 report before concluding the round. Keep the [CA20 briefs](TASK-AGDA-CA20.md) for outstanding owners. No shared session, solver, generator or CI change was approved.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). CA20G and H each land individually with affected clients rechecked. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
