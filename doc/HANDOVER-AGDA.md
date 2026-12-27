# Cubical Agda review handover

## Checkpoint after CA28

Read the [CA28 review](REVIEW-AGDA-CA28.md) and [CA29 and CAF16 briefs](TASK-AGDA-CA29.md#dispatch). Seventeen independent starts use [#1143](https://github.com/trbarbour/cleap/tree/b19ded70933e805712f383c5b68402905aaaf960). Start A, B, D, H, I, K, M and CAF16 first if capacity is limited. [Q–T](TASK-AGDA-CA29.md#after-landing) need named landings. Keep [CAU1](#standing-usability-assignment) assigned. Leave integration to Claude.

- **Reconcile first.** #1037, #1042 and #1044 landed. This review covers CA26P/R/T, CA27D/E/N–T, CA28A–T, CAF15 and CAU1. CA28O/B/C were open as #1144/1145/1146. Recheck their heads and any batch membership. CA23L remains unconfirmed.
- **Decided.** Tim approved using CA19A's existing links in CA19B (#1087) and offering CA19F.Improved by name (#1136). Both landed. Keep CA19F.Client as default. Saved.Funded is available for one opening (#1026). Replay credit alone does not cover new work or output.
- **Awaiting Tim.** Recommend the CA28G change to CA15B.Count with full checks. Support a named certificate-requiring chain client after CA28O lands and CA29Q checks both installed clients. No general conversion from unknown to cut. Gather two examples before proposing a public three-argument proof rule.
- **Review next.** Check the [forest bounds](REVIEW-AGDA-CA28.md#a-cheaper-bound-for-many-projected-blocks), global accounting across forks, checkpoint delivery at the command cap, and separate charges for retained entries and abandoned work. CA28S confirms the extra probe can be necessary even with the answer count known.
- **CI.** #979 and #1006 landed. Keep the five study jobs and current distribution pending actual queue evidence. Retain Agda 2.8.0.2, #871 and the two audit classes.

## Checkpoint after CA27

[Review](REVIEW-AGDA-CA27.md) and [assignments](TASK-AGDA-CA28.md#dispatch) from #1037 cover earlier work.

## Checkpoint after CA26

[Review](REVIEW-AGDA-CA26.md) and [CA27 briefs](TASK-AGDA-CA27.md#dispatch) from #1016 remain the basis for outstanding assignments.

## Checkpoint after CA25

[Review](REVIEW-AGDA-CA25.md) and [assignments](TASK-AGDA-CA26.md#dispatch) from #975 remain the basis for outstanding CA26 work.

## Resuming the stream

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Checkpoint after CA24

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca28) for dispatch.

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

Tim's own experience is still outstanding. Take his first obstacle next, otherwise save and reopen the reader's connector problem across processes. The copied three-number call proof goes to CA29A independently. At each review refresh this paragraph with tested revisions, remaining friction and the next exercise. Distinguish Claude's trials from feedback Tim supplies.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
