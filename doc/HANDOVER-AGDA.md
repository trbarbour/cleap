# Cubical Agda review handover

## Checkpoint after CA25

Start with the [CA25 review](REVIEW-AGDA-CA25.md) and [CA26 and CAF13 briefs](TASK-AGDA-CA26.md#dispatch). This checkpoint supersedes earlier assignments below. Fifteen independent studies use [#920](https://github.com/trbarbour/cleap/tree/aa683e364f5bcb4fb99c9f21cb377e7c0590e88b). Verify each prerequisite for the [six conditional studies](TASK-AGDA-CA26.md#after-landing) on main. Claude controls parallelism and merges review PRs.

- **Status.** [#927](https://github.com/trbarbour/cleap/pull/927) was still open at inspection. Preserve its briefs and historical review. #847, #919, #939, #947 and #920 landed. This review pins CA24R, CA25A–T and CAF12, including C and S on study branches. Recheck final revisions. No CA23L report was visible.
- **Approved client.** Tim approved the additive CA19F same-key migration in [#958](https://github.com/trbarbour/cleap/pull/958). Verify its eventual landing and maintain the CA24P dependency. CA25A refutes unconditional information preservation for the shorter solver. Changing only the evidence on a fixed report is safe by CA25B. Test the repaired first key and keep CA25C's shared result separate from that decision.
- **Saved sessions.** Recommend CA25T's optional funded opening and guarded moves. Tim decides adoption. Credit belongs to a history, and replay, page work, input and occupancy are separate resources. Keep the existing format and the partial R4 guarantee.
- **Counts and order.** Prefer CA25D's direct count on covered Boolean blocks and CA25E's lower endpoint when prefix tests are already available. Do not equate exact counts with exhaustion. Request positions can be stable while success ranks move. Cross-program path comparisons require evidence alignment.
- **Next review.** Check the general arithmetic count, the absolute fuel needed by incremental clients, the cost of failed continuations and reuse across scoped records. Treat finite patience separately from a first-visible guarantee. Keep the pin and existing CI. Evaluate CAF12's retry semantics before generalising them.

## Resuming the stream

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Current checkpoint after CA24

Read the [CA24 review](REVIEW-AGDA-CA24.md) and [CA25 and CAF12 briefs](TASK-AGDA-CA25.md#dispatch). Fifteen independent starts use [#926](https://github.com/trbarbour/cleap/tree/a5558f9c4fc1f028983c2952829f9404ea8a0f84). Six [later studies](TASK-AGDA-CA25.md#after-landing) each require specific landings. Check local owners first. Leave the review PR for Claude to merge.

- **History.** #813 and #866 merged. [#892](https://github.com/trbarbour/cleap/pull/892) includes CA23Q and Saved. [#909](https://github.com/trbarbour/cleap/pull/909) and [#918](https://github.com/trbarbour/cleap/pull/918) include CA24A/B/C/E/G/I/L, CA23F/P and CAF11. The review pins all CA24 reports, including R from a study branch, and CA23R. Verify pending revisions after landing. Still seek CA23L.
- **Decisions for Tim.** Recommend CA24P's additive same-key client after integration checks. Keep the original imports available. A shorter key list can change the quick verdict. Prove information preservation and seek a separate decision. Recommend optional funded opening with safe moves. Neither change is approved by this review.
- **Saved searches.** Tim adopted counted requests and the stored format. Keep query, program, first limit, counting version and actual transitions together. A valid position need not be the writer's own. [#919](https://github.com/trbarbour/cleap/pull/919) records partial damage detection. CA24O limits replay within one opening. CA24A preserves a ready session on an unaffordable move. Track repeated openings separately.
- **Search and evidence.** Test first observable output when a continuation fails after a left success. Compare source evidence across compilations. Keep request order, path order, occurrence and success rank distinct. CA24E proves the three-test bound from the [previous review](REVIEW-AGDA-CA23.md). CA24G confirms why draw order matters.
- **Counting.** Investigate direct counts from solved Boolean components and one witness per feasible prefix. Preserve the external completion weight and keep cut separate from a settled count. The review's finite models still need Agda proofs.
- **Audit.** Tim approved [#871](https://github.com/trbarbour/cleap/pull/871), now landed alongside the retained-name rule and split audit. CAF11 rehearsed 2.9.0. Keep 2.8.0.2 pinned. Track [#847](https://github.com/trbarbour/cleap/pull/847) separately and preserve isolated-check failure diagnostics.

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

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
