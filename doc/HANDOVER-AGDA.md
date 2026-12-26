# Cubical Agda review handover

Use this page to resume independent review of the Cubical Agda (CA) stream of CLeaP in `trbarbour/cleap`. Tim makes project decisions. Claude Code implements and coordinates the work. The reviewer checks the mathematics, architecture and experimental evidence, advises Tim on proposals and prepares the next briefs.

## Starting a fresh conversation

> Resume independent Cubical Agda review in trbarbour/cleap. Read doc/HANDOVER-AGDA.md on main, check what has landed since its checkpoint and identify any review PR already in progress.

1. Record the current `main` SHA. Read the top table of [STREAMS](STREAMS.md), its linked CA plan and [coordinator instructions](../CLAUDE.md). Follow the current brief if it supersedes this checkpoint.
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
