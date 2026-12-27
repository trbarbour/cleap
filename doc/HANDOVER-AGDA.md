# Cubical Agda review handover

## Checkpoint after CA29

[Review and decisions](REVIEW-AGDA-CA29.md) · [CA30 and CAF17 dispatch](TASK-AGDA-CA30.md#dispatch) · [Standing usability assignment](#standing-usability-assignment)

- **Basis.** [#1199](https://github.com/trbarbour/cleap/tree/087b1f369ed54d39dcb70968ec6951830119a4de) contains #1144–1146, CA29A–T and CAF16. Check local owners including CA23L. Claude owns integration.
- **Tim approved CA28G and CA28O, conditional on comparison for O.** CA28G already landed via #1149 and #1173. CA29Q (#1187 via #1193) proves exact equality with both installed clients on certified chains. For prior decisions use ordinary search as reference. The [condition is met](REVIEW-AGDA-CA29.md#tims-decisions). CA30A alone installs the opt-in certified client. Keep the default and Improved. Defer the distinct automatic proposal. Of 286 unresolved bundle cases, 162 exhausted.
- **Next.** Start A, B, D, H, K, M, N and CAF17 first if capacity is limited. Nine more can start independently. [Q–T](TASK-AGDA-CA30.md#after-landing) wait for named landings. Keep CAU1 assigned.
- **Review next.** Verify the client’s import closure and caller, the CA29S guard converse, the triple correction to CA29D and rollback funding at the desk cap. Check CA29J’s CSV header fix and six-job tail costs after #1152. No further workflow changes proposed.

## Checkpoint after CA28

[CA28 review](REVIEW-AGDA-CA28.md) and [CA29 briefs](TASK-AGDA-CA29.md#dispatch) from #1143. The checkpoint above resolves the two pending decisions.

## Checkpoint after CA27

[Review](REVIEW-AGDA-CA27.md) and [assignments](TASK-AGDA-CA28.md#dispatch) from #1037 cover earlier work.

## Checkpoint after CA26

[Review](REVIEW-AGDA-CA26.md) and [CA27 briefs](TASK-AGDA-CA27.md#dispatch) from #1016 remain the basis for outstanding assignments.

## Checkpoint after CA25

[Review](REVIEW-AGDA-CA25.md) and [assignments](TASK-AGDA-CA26.md#dispatch) from #975 remain the basis for outstanding CA26 work.

## Resuming the stream

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Checkpoint after CA24

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca29) for dispatch.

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

Tim's own experience is still outstanding. Take his first obstacle next, otherwise save and reopen the reader's connector problem across processes. [CA29A](reports/REPORT-CA29A.md) found `Link.Spine.call-of` already shared. Try it in the guide at its pin and on main. No newer CAU1 trial was recorded by #1199. At each review refresh this paragraph with tested revisions, remaining friction and the next exercise. Distinguish Claude's trials from feedback Tim supplies.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
