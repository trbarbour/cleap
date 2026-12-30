# Cubical Agda review handover

## Checkpoint after CA34

[CA34 review](REVIEW-AGDA-CA34.md) · [CA35 and CAF22 briefs](TASK-AGDA-CA35.md#dispatch) · [Standing usability assignment](#standing-usability-assignment)

- **Basis.** [Main through #1505](https://github.com/trbarbour/cleap/tree/7e6261fac493e606c37f0c6597398a549b8a5fa4) contains #1439, CA34A–T, CAF21 and both CAU1 updates. #1496 moved to eleven jobs and shortened CA25Q. Use CAF21 §10’s corrected replay (#1500) and observe actual runs.
- **Tim’s decisions delivered.** #1493 via #1501 adopted builtin equality in CA31I.Place. #1502 installed Saved.Driver and Saved.Replies. Keep Client as default, Certified opt-in and CA34T’s format private. CA34P still needs a proof that a numeral contributes no keys in the installed route.
- **Semantics.** CA34Q derives dependent sites. A question at depth k concerns y = x − k for all x > k. A branch-specific exclusion can require an explicit guard. CA34R rules out savings from both proposed endpoint tests. CA34S certifies counts without classes, with no repeat payment. Try the [empty-triple test](REVIEW-AGDA-CA34.md#a-stronger-stopping-test-from-the-same-ledger).
- **Dispatch.** Prioritise A, B, D, I, J, N, P and CAF22. Nine more independent starts. [Q–T](TASK-AGDA-CA35.md#after-landing) wait for named landings. Check local owners including CA23L. Preserve CAU1. Claude chooses concurrency and merges.
- **Review next.** Check the guarded source examples, certificate cost including ledger reads, driver reuse, and whether the numeral proof removes the measured walk. CA33J residency was corrected in #1443. Use frequent full collections for live data and separate timing runs.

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

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Checkpoint after CA24

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca34) for dispatch.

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

Tim reserved **one ongoing Claude thread** for [CAU1](TASK-AGDA-CAU1.md). The [guide](GETTING-STARTED-AGDA.md) now covers source questions (#1441) and the shared driver (#1505). [Claude’s report](reports/REPORT-CAU1.md) records steps 1–9 in order on one fresh checkout of `587cc97b596b432b5c3097c3bceb6f81308cb4c6` with a warm Nix store in 4 min 4 s. Printed blocks and four deliberate refusals matched. Step 5 now has a restore command. This revision supersedes the older two-checkout instructions.

Tim’s own run remains outstanding. Take his first obstacle first. Otherwise repeat the prose-only edits omitted in the last scripted trial and check recovery on NixOS. CA35I owns a separate driver example. Record tested revisions, friction and next steps at every review.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
