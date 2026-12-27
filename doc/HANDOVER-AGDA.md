# Cubical Agda review handover

## Checkpoint after CA26

Read the [CA26 and CAF13 review](REVIEW-AGDA-CA26.md) and [CA27 and CAF14 dispatch](TASK-AGDA-CA27.md#dispatch). Claude can start A–N and CAF14 independently on [#1005](https://github.com/trbarbour/cleap/tree/d4b040b4e08da41f331411834f5893cb8300a5ec). Prioritise A, D, E, G, I, M and CAF14 if capacity is tight. [O–T](TASK-AGDA-CA27.md#after-landing) need named landings. Leave this review PR for Claude.

- **Reconcile first.** #975 and #958 landed. The review pins CA26A–O, Q, S and CAF13, including branch reports. Compare these with actual batch members. CA25C (#992) and CA25S (#1012) were unchanged. Check CA23L locally. Preserve [CA26P/R/T](TASK-AGDA-CA26.md#after-landing) and outstanding CA25 owners. Check for new reports before assigning successors.
- **Pending decisions for Tim.** Keep the approved same-key client. Recommend the repaired solver with sum evidence and both indexes by name, subject to a direct installed-client check. A shorter solver can lose either status. CA19F's first distinct key uses last occurrences. Test x,y,x. Prefer sparse CA19B conditions at the next revision after checking downstream dependencies.
- **Review next.** Require uniform completion proofs and handle overlapping projections before summing. Check the count-only minimax argument against reachable sessions and distinguish status and cost. For arithmetic, check the prepared step is shared across updates and endpoints remain separated. Bound nested live records and abandoned work.
- **Saved searches.** Preserve partial R4 and existing text. Reserve replay credit for interleaved openings if promising progress. Separate new work, emitted data and a final checkpoint from replay. Check command exhaustion before claiming eventual delivery.
- **CI.** Leave #979 and #1006 with their owners. Five study jobs passed the reviewed run. Seek repeated queue, runtime and memory evidence. Keep retry eligibility narrow. Keep Agda 2.8.0.2 pinned. CAF11's 2.9.0 rehearsal did not change that decision. Retain #871 and the split audit.

## Checkpoint after CA25

[Review](REVIEW-AGDA-CA25.md) and [assignments](TASK-AGDA-CA26.md#dispatch) from #975 remain the basis for outstanding CA26 work.

## Resuming the stream

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Checkpoint after CA24

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca26) for dispatch.

## Starting a fresh conversation

> Resume independent Cubical Agda review in trbarbour/cleap. Read doc/HANDOVER-AGDA.md on main, check what has landed since its checkpoint and identify any review PR already in progress.

1. Record the current `main` SHA. Read the top table of [STREAMS](STREAMS.md), its linked CA plan and [coordinator instructions](../CLAUDE.md). Use the newest CA dispatch. Older plans below are historical.
2. Check open PRs, recent merges and batch membership. A closed study may have landed inside a batch. Verify the exact member head and files on the landed tree. Check for an existing review branch before drafting another. GitHub cannot tell you every local assignment.
3. Compare each new [report](reports/) and [trace](trace/) with its brief, Agda declarations, executable entry point and relevant checks. Separate what is proved, tested, measured or conjectured. State what you reran. Identify missing hypotheses, give small counterexamples and say which proposals to accept, restrict or defer.
4. When Tim requests another round, put the review and actionable briefs in Markdown. Update the CA pointers in the coordinator documents and refresh the checkpoint below in the same PR. Preserve concurrent edits from the other streams. Give Tim a concise answer with links and any outstanding decisions.

## Standing decisions

- **Host and computation.** Investigate whether CLeaP could be developed for production on Agda. Lean remains the production host. Keep constructive proofs, executable definitions, explicit conversion maps and their certificates in the Cubical-compatible core. Full and erased Cubical experiments remain provisional. The [CA7 and CU0 review](REVIEW-CA7-CU0.md) and [CA8 report](reports/REPORT-CA8.md) explain why the compiled client can use a certificate without computing univalent transport. Reopen compiler work for a concrete unmet need.
- **Trust boundary.** Apply the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness) throughout the import graph. Both use safe Cubical-compatible checking with fatal warnings. Verified core imports only core project modules. Only executable support may use `Agda.Builtin.Strict` under the approved policy. Keep foreign I/O, provisional experiments and adverse fixtures outside both classes. Check the role and dependency closure of each new module.
- **Observable behaviour.** Keep strict depth-first search as the reference. Specify the observer before changing a representation. For an ordered reader check order, multiplicity, initial decisions, fuel and cut versus exhaustion. For a resumable reader also check subsequent requests. Two paths returning the same value can have different origins. One path leaving a bit open can have two satisfying completions. See [CA13H](NOTE-CA13H.md) and [changing a representation](ARCHITECTURE.md#changing-a-representation).
- **Decisions reserved to Tim.** Bring back proposed production adoption, host or pin changes, changes to guarantees or audit policy, and external communication. Leave upstream drafts unsent. Keep Lean and foundations moving independently.

## Earlier reviews

[CA22](REVIEW-AGDA-CA22.md) covers the restart counterexample. [CA23](REVIEW-AGDA-CA23.md) corrects the account of compiled single-block demand and reviews Saved. Use the current checkpoint above for subsequent landings and assignments.

## Standing usability assignment

Tim reserved **one ongoing Claude thread** for CA usability and documentation. Keep [CAU1](TASK-AGDA-CAU1.md) active across rounds, with one owner at a time. The first task is a clean run of [the tutorial in #1042](https://github.com/trbarbour/cleap/pull/1042), including the Agda equality, its expected failures and the change from twos to threes. The initial review checked the model and shell syntax. A compiled walkthrough still needs evidence.

At each review check [CAU1's progress](https://github.com/trbarbour/cleap/pulls?q=is%3Apr+CAU1), then refresh this paragraph with the tested guide and source revisions, the first outstanding obstacle and the next user exercise. Keep the assignment even when the current exercise is complete. Preserve any feedback from Tim separately from Claude's own trials.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
