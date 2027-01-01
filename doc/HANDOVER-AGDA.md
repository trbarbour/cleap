# Cubical Agda review handover

## Checkpoint after CA37

[CA37 review](REVIEW-AGDA-CA37.md) · [CA38 and CAF25 briefs](TASK-AGDA-CA38.md#dispatch) · [Standing usability assignment](#standing-usability-assignment)

- **Basis.** [Main through #1699](https://github.com/trbarbour/cleap/tree/ee6f58ca95016c5ff6ebb078d4919f7ee78657e3) contains #1637, CA37A–T, CAF24, CAU1’s recovery exercise and I50. Tim chose on 31 December to keep displays fixed while searches are stored. Keep the owner, envelope and restart studies private. Keep Client as default, GivenAmount and Certified opt-in. CA37P needs no interface change.
- **Counting.** Read CA37E §5 alongside CA36R. Of the 906, 905 genuinely overlap, four of those in a different group. Family 311 has no such overlap. CA37F §2 and Anchor’s opening comment reverse the inequality. The code proves a lower bound on the common count. Test the [universe cap and pivot bound](REVIEW-AGDA-CA37.md#two-bounds-to-try-first). Compare direct and short-prefix routes over the full sample before recommending a named option. Unique direct subset payments still need a proof.
- **Callers.** CA37Q’s z ≥ 16 strategy is measured on one bundle. Check fresh workloads and dependence on private names. Keep the intersection of published intervals and reserve rotation for fairness. CA37T assumes the right search, layout and displayed number. A stop within a multi-page command still needs proof.
- **Dispatch.** Prioritise D, E, F, G, K, A, I and CAF25. Nine more independent starts. [Q–T](TASK-AGDA-CA38.md#after-landing) require named results. Check local assignments including CA23L. Reserve CAU1. Claude chooses concurrency and merges.
- **CI.** Keep fourteen study jobs and three roots shares. Look again at 3,900 files or 1,600 seconds on a study job or share. Trial progress logging privately. Follow [I50](trace/I50.md) and CHECKS rule 5 for eligible study scripts. Full CI still runs on shared landings.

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

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Checkpoint after CA24

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca37) for dispatch.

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

Tim reserved **one ongoing Claude thread** for [CAU1](TASK-AGDA-CAU1.md). The [guide](GETTING-STARTED-AGDA.md) pins steps 1–9 to `587cc97b596b432b5c3097c3bceb6f81308cb4c6`. Optional step 10 uses #1569 separately. [Claude’s report](reports/REPORT-CAU1.md) §12 records the full nine-step guest trial. §13 covers #1644’s step 7 recovery exercise on NixOS, repeated blocks and offline shell restarts. Unchanged steps 2–5 and 8–10 were outside that repeat.

Tim’s own trial remains open. Take his first obstacle first. Otherwise provide a short route to the first answer and a later return. Retain the newest successful text, allow the cumulative number of calls and preserve that text on failure. Keep the display fixed. Record tested revisions, coverage, friction and next steps with each review.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
