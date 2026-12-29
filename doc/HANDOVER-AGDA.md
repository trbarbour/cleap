# Cubical Agda review handover

## Checkpoint after CA33

[CA33 review](REVIEW-AGDA-CA33.md) · [CA34 and CAF21 briefs](TASK-AGDA-CA34.md#dispatch) · [Standing usability assignment](#standing-usability-assignment)

- **Basis.** [Main through #1437](https://github.com/trbarbour/cleap/tree/792233c37b65f754441c27bf58c994f6867b4e09) contains #1378, CA33A–T, CAU1’s guide update (#1382) and CAF20. Nine study jobs are in place (#1380). Observe at 3,250 files or 1,600 seconds on any job. Keep the single queue and rule 5.
- **Decisions.** Keep Client as default and Certified opt-in. CA33P’s held-out data do not justify installing the adaptive credit rule. Test CA33N’s second fuel comparison fix in the actual decoder. Defer changes to Saved and its formats.
- **Source semantics.** CA33A proves the connector equation from the declaration. The value link alone allows reversed order. CA33B counts remaining open questions. CA33Q translates questions at the call’s actual draw, bound and supply. Raw decision keys are not portable. A question about zero can be unasked.
- **Counting and paging.** CA33R closes the plane example at 4,078. CA33E’s tightness theorem is about region sizes. Check [additional restrictions for blocks](REVIEW-AGDA-CA33.md#a-constructive-test-for-four-blocks). CA33M’s minimum credit stands, but the short page need not come first if a full page comes last.
- **Dispatch.** Prioritise A, B, D, E, I, M, N and CAF21. Nine more starts are independent. [Q–T](TASK-AGDA-CA34.md#after-landing) wait for named landings. Check local owners including CA23L. Preserve CAU1. Claude chooses concurrency and merges.
- **Review next.** Check dependent source questions, the common driver on two clients, proof of no duplicate payments, block-specific interval gains and decoder timings. Look for evidence of a real caller before proposing installation.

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

Historical [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 briefs](TASK-AGDA-CA25.md#dispatch). Use the [current checkpoint](#checkpoint-after-ca33) for dispatch.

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

[#1382](https://github.com/trbarbour/cleap/pull/1382) delivered the fuel exercise and a saved connector search across processes. Claude tested steps 6–7 at `73d6ec9b` and `5a3df3da`, and optional proof step 8 at `5a3df3da` only. Replay at 30 steps yielded the remaining answer and exhaustion. At 20 the reader reported ten missing. Tim’s own first session remains open. Take his first obstacle first, otherwise demonstrate CA33Q’s question translation in a separate checkout at #1437. CA34I privately tests factoring the duplicated driver and owns no guide files. Record tested revisions, remaining friction and the next exercise at each review.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
