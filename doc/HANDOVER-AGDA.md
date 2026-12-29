# Cubical Agda review handover

## Checkpoint after CA32

[CA32 review](REVIEW-AGDA-CA32.md) · [CA33 and CAF20 briefs](TASK-AGDA-CA33.md#dispatch) · [Standing usability assignment](#standing-usability-assignment)

- **Basis.** [Main through #1375](https://github.com/trbarbour/cleap/tree/5a3df3da925f27308e7ec899c02aec2e32423e3e) includes #1315, CA32A–T, CAF19 and the #1313 repair. #1350 moved to eight study jobs. #1371 implements Tim’s decision to exclude idle time outside CI from the two timing rules. Use current CHECKS rule 5.
- **Decisions.** Keep Client as default and Certified opt-in. CA32A proves the connector call against nested loops for all bounds and fuel when both draws remain open. Exhaustion needs b + c, though all solutions may appear sooner. CA32B’s finite dispatch and CA32Q’s metered hunt remain experiments. No shared adoption proposed.
- **Observation boundaries.** CA32I and T restore a reachable place including its current row. A text cannot attest to prior consumption. CA32M migration consumes T on replay before the new desk can reserve credit. CA32N charges promised work and nodes. Keep the private formats separate from Saved.
- **Dispatch.** Prioritise A, B, D, E, I, N, P and CAF20. Nine other starts are independent. [Q–T](TASK-AGDA-CA33.md#after-landing) wait. Check local owners including CA23L. Claude chooses concurrency and merges.
- **Review next.** Inspect the source translation and preset keys, the [cube stopping test](REVIEW-AGDA-CA32.md#close-the-gap-on-the-cube), the [four-set interval](REVIEW-AGDA-CA32.md#when-is-the-fourth-question-necessary), shared plan headers, large numeric inputs and eight-job headroom.

## Checkpoint after CA31

[CA31 review](REVIEW-AGDA-CA31.md) and [CA32 briefs](TASK-AGDA-CA32.md#dispatch) from #1312 cover the first packaged guide example and CA31K’s memory repair.

## Checkpoint after CA30

[CA30 review](REVIEW-AGDA-CA30.md) and [CA31 briefs](TASK-AGDA-CA31.md#dispatch) from #1257 record the delivered client and correction to the replay reserve.

## Checkpoint after CA29

[CA29 review](REVIEW-AGDA-CA29.md) and [CA30 briefs](TASK-AGDA-CA30.md#dispatch) from #1199 record the CA28G and CA28O decisions.

## Checkpoint after CA28

[CA28 review](REVIEW-AGDA-CA28.md) and [CA29 briefs](TASK-AGDA-CA29.md#dispatch) from #1143. The CA29 review records both decisions.

## Checkpoint after CA27

[Review](REVIEW-AGDA-CA27.md) and [assignments](TASK-AGDA-CA28.md#dispatch) from #1037 cover earlier work.

## Checkpoint after CA26

[Review](REVIEW-AGDA-CA26.md) and [CA27 briefs](TASK-AGDA-CA27.md#dispatch) from #1016 remain the basis for outstanding assignments.

## Checkpoint after CA25

[Review](REVIEW-AGDA-CA25.md) and [assignments](TASK-AGDA-CA26.md#dispatch) from #975 remain the basis for outstanding CA26 work.

## Resuming the stream

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Checkpoint after CA24

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca32) for dispatch.

## Starting a fresh conversation

> Resume independent Cubical Agda review in trbarbour/cleap. Read doc/HANDOVER-AGDA.md on main, check what has landed since its checkpoint and identify any review PR already in progress.

1. Record the current `main` SHA. Read the top table of [STREAMS](STREAMS.md), its linked CA plan and [coordinator instructions](../CLAUDE.md). Use the newest CA dispatch. Older plans below are historical.
2. Check open PRs, recent merges and batch membership. A closed study may have landed inside a batch. Verify the exact member head and files on the landed tree. Check for an existing review branch before drafting another. GitHub cannot tell you every local assignment.
3. Compare each new [report](reports/) and [trace](trace/) with its brief, Agda declarations, executable entry point and relevant checks. Separate what is proved, tested, measured or conjectured. State what you reran. Identify missing hypotheses, give small counterexamples and say which proposals to accept, restrict or defer.
4. When Tim requests another round, put the review and actionable briefs in Markdown. Update the CA pointers in the coordinator documents and refresh the checkpoint above in the same PR. Preserve concurrent edits from the other streams. Give Tim a concise answer with links and any outstanding decisions.

## Standing decisions

- **Host and computation.** Investigate whether CLeaP could be developed for production on Agda. Lean remains the production host. Keep constructive proofs, executable definitions, explicit conversion maps and their certificates in the Cubical-compatible core. Full and erased Cubical experiments remain provisional. The [CA7 and CU0 review](REVIEW-CA7-CU0.md) and [CA8 report](reports/REPORT-CA8.md) explain why the compiled client can use a certificate without computing univalent transport. Reopen compiler work for a concrete unmet need.
- **Trust boundary.** Apply the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness) throughout the import graph. Both use safe Cubical-compatible checking with fatal warnings. Verified core imports only core project modules. Only executable support may use `Agda.Builtin.Strict` under the approved policy. Keep foreign I/O, provisional experiments and adverse fixtures outside both classes. Check the role and dependency closure of each new module.
- **Observable behaviour.** Keep strict depth-first search as the reference. Specify the observer before changing a representation. For an ordered reader check order, multiplicity, initial decisions, fuel and cut versus exhaustion. For a resumable reader also check subsequent requests. Two paths returning the same value can have different origins. One path leaving a bit open can have two satisfying completions. See [CA13H](NOTE-CA13H.md) and [changing a representation](ARCHITECTURE.md#changing-a-representation).
- **Decisions reserved to Tim.** Bring back proposed production adoption, host or pin changes, changes to guarantees or audit policy, and external communication. Leave upstream drafts unsent. Keep Lean and foundations moving independently.

## Earlier reviews

[CA22](REVIEW-AGDA-CA22.md) covers the restart counterexample. [CA23](REVIEW-AGDA-CA23.md) corrects the account of compiled single-block demand and reviews Saved. Use the current checkpoint above for subsequent landings and assignments.

## Standing usability assignment

Tim reserved **one ongoing Claude thread** for [CAU1](TASK-AGDA-CAU1.md). The [guide](GETTING-STARTED-AGDA.md) now includes a separate client and saved searches. [Claude's report](reports/REPORT-CAU1.md) records the successful cold run of guide `f9656b0f` against source `73d6ec9b` and main `4cbef565`, including expected Agda failures. The later client driver and replay steps were also tried on `97e32c45` and `00ab5f02` respectively (#1114, #1116, #1122).

Tim’s own experience is still outstanding. Take his first obstacle first. No newer CAU1 trial is recorded by #1375. Confirm the owner and deliver the [CA32A fuel exercise](reports/REPORT-CA32A.md), then the cross-process connector save and reopen exercise. [CA31A](reports/REPORT-CA31A.md) separately checked Certified with the guide’s Stock module. Use `left []` and keep newer imports in an optional versioned example. Record exact tested revisions, remaining friction and the next exercise at each review. Distinguish Claude’s trials from Tim’s feedback.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
