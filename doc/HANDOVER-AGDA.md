# Cubical Agda review handover

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Current checkpoint after CA23

Use the [CA23 review](REVIEW-AGDA-CA23.md) and [CA24 and CAF11 dispatch](TASK-AGDA-CA24.md#dispatch) ahead of earlier checkpoints and assignment lists. Fifteen independent starts use [#863](https://github.com/trbarbour/cleap/tree/01be3ec847ba15075c2f918e327ed5881e20bc81). Five [later studies](TASK-AGDA-CA24.md#after-landing) have separate prerequisites. Check assignments locally. Tim wants Claude to merge the review through the shared queue. [#813](https://github.com/trbarbour/cleap/pull/813) was still open at inspection. Keep its historical review and briefs when integrating.

- **Landed since the previous review.** #785 and #807 split the audit and added the retained-name check. [#861](https://github.com/trbarbour/cleap/pull/861) includes CA11J change 11, CA23B/C/D/G/M/N and CAF10. CA20G is already landed. Keep the two-class rule and constructive core.
- **Saved searches.** Tim adopted the format. [#862](https://github.com/trbarbour/cleap/pull/862) includes CA23O. Check its final revision against the review. A canonical text need not encode the writer's actual position. Insertions and deletions can escape detection. Distinguish header admission, replay validation and real history. CA23D establishes a cumulative replay cap across moves. Keep a ready session if a move cannot be funded.
- **Corrections and results.** CA23G corrects my earlier reading of CA22E. A single answer can force only one compiled valuation. Price later blocks on demand. Prefer CA23M for the fee study at every fuel. The two-adjustment bound has a paper argument in the review. CA23N makes the choice of traversal observable. Treat assignment position, success rank and distinct projection separately.
- **Decisions for Tim.** Consider CA23Q for CA19F after validating settlement through the package. Recommend CAF10 P2 on pin changes and a trial of P1 before any gate change. Track the coordinator's [third study job](https://github.com/trbarbour/cleap/pull/847) independently.
- **Next review.** Check CA23L and R, the final CA23F and P revisions seen on study branches, and changes to other pending reports against the pinned links. Preserve previous owners. No shared solver, pin or host change is authorised by these briefs.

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

## Checkpoint at the [CA21 review](REVIEW-AGDA-CA21.md)

[CA22 and CAF9](TASK-AGDA-CA22.md) provide fourteen independent starts on [#746](https://github.com/trbarbour/cleap/tree/cf83846ae29528ce7e2e739ab03a8aba67974fe8) and four [conditional studies](TASK-AGDA-CA22.md#after-landing). Verify each prerequisite on main before releasing it. Keep existing local assignments. [#728](https://github.com/trbarbour/cleap/pull/728) landed CA20B/D/F/L. CA20H landed individually. At inspection CA20A/G/M were pending. The [CA20 review](REVIEW-AGDA-CA20.md) covers their earlier revisions.

- **Audit first.** CAF8 found that a local primitive declaration can evade the intended class boundary. Check new modules explicitly. Prototype declaration checks and investigate joint imports. Tim decides policy and whether to try distributed collection. Leave CI and the gate unchanged.
- **Checkpoint decision.** Favour an optional counted operation on both stores, pending the integrated client and compiled controls. A number past exhaustion can reproduce future replies while failing validation. Record actual transitions, query identity and version.
- **Answers and clients.** Keep unresolved assignment weight separate from future wins. Test coverage before promising a permutation. Prove source separation at the actual environment, then use real remaining fuel. Keep the source certificate, ordered result and exhaustion proof distinct.
- **Next review.** Check final landed revisions against the pinned reports. Seek CA21H/I/J/M, absent at inspection, and retain their [existing briefs](TASK-AGDA-CA21.md). No new shared interface, host, pin or generator decision has been made.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Keep CA20G's landing individual and recheck affected clients. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
