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

## Checkpoint at the [CA22 review](REVIEW-AGDA-CA22.md)

[CA23 and CAF10](TASK-AGDA-CA23.md#dispatch) give Claude fifteen independent starts on [#766](https://github.com/trbarbour/cleap/tree/ebae456899639f7dd39a180768dd92b1036548c9). Verify the named prerequisites separately for [O–S](TASK-AGDA-CA23.md#after-landing). CA20 repairs have landed. Batch #798 includes CA21H/I/K and CA22A. The review pins CA21H/I/J/M, CA22A–O and CAF9B, including F and N on study branches. Check provisional results against final revisions. Preserve CA22P and look for its report next.

- **Counted requests.** Tim approved CA11J change 11. [#812](https://github.com/trbarbour/cleap/pull/812) was pending at inspection. Keep the session between pages where possible. Save actual transitions with counting version, query identity, order and first limit. A trusted resume can silently clamp an overrun. External marks and restart policy remain open.
- **Validation.** CA22M bounds uninterrupted replay. Moving during validation resets progress. Nine steps suffice for uninterrupted rejection in the example, yet two moves can cost 25. Check a cumulative cap and distinguish pending from invalid.
- **Answers and clients.** Preserve order, multiplicity and coverage hypotheses. Separate assignment weight from eventual wins, projection from occurrence, source independence from runtime evidence, and verdict alone from joint demand. Leave automatic solver selection open.
- **Audit.** #756 supersedes CAF9A and prohibits primitive declarations and builtin bindings in both classes. CAF9B shows a joint import can miss conflicts. Tim approved the split [#785](https://github.com/trbarbour/cleap/pull/785) and borrowed-name check [#807](https://github.com/trbarbour/cleap/pull/807), both pending at inspection. Verify final revisions, clean import order and hosted costs. Retained definitions cannot establish full order independence.

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). Leave review PRs for Claude to merge unless Tim directs otherwise. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
