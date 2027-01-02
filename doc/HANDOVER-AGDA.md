# Cubical Agda review handover

## Checkpoint after CA39

[Interim review](REVIEW-AGDA-CA39.md) · [CA40 and CAF27 for Codex](TASK-AGDA-CA40.md#dispatch) · [Standing usability assignment](#standing-usability-assignment)

- **Basis.** [Main through #1812](https://github.com/trbarbour/cleap/tree/5db1ff213bb5bfdeff0ac48fdbcfa8a06a493f42) includes CA39A–J, L, P and CAF26. E and F landed together during review. Recheck K #1811 and M #1814 against the reviewed heads before relying on them. Check N, O and CAU1 for new reports. [CA39Q–T](TASK-AGDA-CA39.md#after-landing) have their prerequisites. Retain their owners and verify local assignments including CA23L.
- **Guards.** A proves the minimum. B is a partial fast refusal. Preserve names, written exclusions and selected routes. P separates arbitrary guards at low fuel. The [minimum case](REVIEW-AGDA-CA39.md#why-minimum-choices-may-agree-at-every-fuel) has a rank argument and independent checks through six. CA40A and B precede N’s proof. Keep target-only as the private bundle baseline.
- **Counting.** Direct first for exact counts. Tim selected [Capped](../agda/clients/CA37G/Capped.agda) by name in #1761 for distinct visible rows. Keep `unknown` as default. Study reuse by original occurrence, visible splits and single-turn monitoring privately. G proves cap containment for equal-credit client-first runs. L permits bypassing one global check at reachable looks with multiple queues. Singletons can change publication.
- **Recovery.** I requires independent command evidence. J assumes single ownership and atomic replacement. Preserve the fixed display and verify recovery after a second interruption. Do not infer history from surviving text or replay credit from possible endings.
- **Dispatch.** Start CA40A, B, D, F, I, K and CAF27 first. Six more independent tasks and [four gated studies](TASK-AGDA-CA40.md#after-landing). Keep one Codex thread for CAU1. Codex handles concurrency and merging. Keep the single queue, CHECKS rule 5 and seventeen studies plus four shares pending CAF27.

## Checkpoint after CA38

[CA38 review](REVIEW-AGDA-CA38.md) and [CA39 briefs](TASK-AGDA-CA39.md#dispatch) from #1761 cover the preceding dispatch.

## Checkpoint after CA37

[CA37 review](REVIEW-AGDA-CA37.md) and [CA38 briefs](TASK-AGDA-CA38.md#dispatch) from #1699 cover the previous round.

## Checkpoint after CA36

[CA36 review](REVIEW-AGDA-CA36.md) and [CA37 briefs](TASK-AGDA-CA37.md#dispatch) from #1632 cover the previous round.

## Checkpoint after CA35

[CA35 review](REVIEW-AGDA-CA35.md) and [CA36 briefs](TASK-AGDA-CA36.md#dispatch) from #1569 cover the previous round.

## Checkpoint after CA34

[CA34 review](REVIEW-AGDA-CA34.md) and [CA35 briefs](TASK-AGDA-CA35.md#dispatch) from #1505 cover the previous round.

## Checkpoint after CA33

[CA33 review](REVIEW-AGDA-CA33.md) and [CA34 briefs](TASK-AGDA-CA34.md#dispatch) from #1437 cover the previous round.

## Checkpoint after CA32

[CA32 review](REVIEW-AGDA-CA32.md) and [CA33 briefs](TASK-AGDA-CA33.md#dispatch) from #1375 cover the cube and four-set proposals.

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

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. The programming agent (Codex) implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Checkpoint after CA24

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca39) for dispatch.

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

Keep **one ongoing Codex thread** for [CAU1](TASK-AGDA-CAU1.md). [The guide](GETTING-STARTED-AGDA.md) now has a short first session and return instructions (#1710). Keep steps 1–9 on `587cc97b596b432b5c3097c3bceb6f81308cb4c6`, optional step 10 on #1569. [The CAU1 report](reports/REPORT-CAU1.md) §§12–14 records the full NixOS guest run, recovery exercise and separate short-path trial. Tim’s own experience is still open.

Address his first obstacle first. Otherwise demonstrate the capped count on a separate #1761 checkout without lengthening the first session. Record revisions, coverage, friction and next steps. For recovery retain complete lines only, the latest successful text, cumulative calls and one display. CA38T requires a genuine single-owner transcript. Keep the character-to-byte boundary, string premises and interrupted replacement explicit.

## Parallel work and landing

Tim wants the programming agent to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for the programming agent to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
