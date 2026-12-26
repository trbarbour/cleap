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

## Checkpoint after [#691](https://github.com/trbarbour/cleap/pull/691)

At [3c559b9](https://github.com/trbarbour/cleap/tree/3c559b9d9bf70fd102be29a21d5521526b92607e), CA19A–L and CAF7 had landed. The [review after #653](REVIEW-AGDA-AFTER-653.md) evaluates all thirteen reports. The [CA20 and CAF8 briefs](TASK-AGDA-CA20.md#dispatch) specify fourteen independent studies based on the earlier landed tree at #675. Use the SHA in those briefs for their experiments. This table records questions to review, not claims of completion or availability.

| Studies | What to establish |
| --- | --- |
| CA20A, F, M | Combine indexed answers and direct payment status under joint demand. Separate guard support from the cost of all draws. Justify the fee query separately. |
| CA20B–E | Share route decisions, distinguish permutations from literal enumeration order, resume stopped prefixes in place and count tagged completions with local weights. |
| CA20G, H | Repair repeated compiled work in interrupted advances and pruned reports. Verify inner call counts under forcing and retain a deliberately broken control. Equality of results alone cannot show sharing. |
| CA20I–K | Measure actual transitions in one pass. Test whether the first limit and spent transitions suffice for exact replay for a fixed query and transition semantics. Check origins across stores. An answer ordinal alone may replay failures. |
| CA20L | Compare precomputing independent work with fresh searches at actual remaining budgets. The evidence so far argues against a shared cache. |
| CAF8 | Trial isolated audit jobs with fresh evidence and exact global coverage. Keep CI unchanged pending evidence and a decision. |

## Parallel work and landing

Tim wants Claude to choose concurrency according to capacity. Prefer useful independent work while CI runs. Check ownership first. Give each study a fixed landed basis, disjoint files, explicit acceptance tests and a negative control. No pending or sibling result supplies a premise, expected output or benchmark baseline. Where a theorem fails, preserve the counterexample and prove the strongest useful correction. Stagger large checks and reserve exclusive timing slots across streams.

Use one integration queue under [CLAUDE.md](../CLAUDE.md#pull-request-integration) and [CHECKS rule 5](CHECKS.md). CA20G and H each land individually with affected clients rechecked. Keep historical measurements tied to their original sources. When authorised to merge a review, coordinate with the integrator, verify review and required checks against the current base and head, then confirm the files on `main`. If a conversation ends mid-merge, begin by checking that PR.
