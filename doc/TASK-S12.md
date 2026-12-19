# Task brief: step S12 (one prepared value in the pruned visit)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-S11-V12-G1-P12-E6.md` (its section on S11), `doc/reports/REPORT-S11.md` (F2), and `doc/DESIGN.md` D36

## Goal and scope

Step S11 made the reference visit take a post's children and refusal from one prepared value. The pruned visit `pvisit` (`KicsLean/BranchPrune.lean`), which is the one that runs, still reaches the preparation through `bchildren` and through `precord`; the counter and delivery modules restate it. This step carries S11 through.

Parts, in stop order:

- **S12.1** The shared decision.
- **S12.2** `pvisit` on it, beside the old; equality of the whole output.
- **S12.3** Counters and delivery.
- **S12.4** The old definitions retired.

You may edit `KicsLean/BranchSearch.lean`, `KicsLean/BranchPrune.lean`, `KicsLean/BranchPar.lean`, `KicsLean/BranchRounds.lean`, `KicsLean/Counters.lean`, `KicsLean/BranchDelivery.lean`, `KicsLean/DeliveryPolicy.lean`, `KicsLean/Prediction.lean` and `Cleap/Tests/K7Rounds.lean`. `doc/TASK-G2.md` may add a flag to the round's result; if both steps touch one structure, the later one merges `main` first.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| F1 | What is shared | One function from a probe and a branch to the children and the optional refusal. `bvisit` and `pvisit` both call it. Neither restates the post rule. |
| F2 | What isn't | Pruning, the split of credit and all accounting stay in `pvisit`. The shared function knows nothing of credit. |
| F3 | Equality | `pvisit_eq`: the entire output equals the old definition's, residual credits, calls and spent counters included. The old definition is kept under a reference name until then. |
| F4 | Larger operations | `Counters` and `BranchDelivery` are read for paths that recompute children and also call the visit. Each is either changed to use the visit's result, with equality, or listed in the report as still computing twice. |
| F5 | No timing claim | As in S11. D36's wording stays "by agreement" for any path F4 lists. |
| F6 | Cost policy | Unchanged. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | `pvisit t n r = pvisitRef t n r` | Required for S12.2 |
| H2 | Every theorem that mentioned `pvisit` or `precord` keeps its statement | Required |
| H3 | F4's equalities, one per changed path | Required for S12.3 |

## Tests

| Id | Test |
| --- | --- |
| T1 | A post that opens a path and is then pruned. |
| T2 | A refusal arriving at a result that already has a refusal list. |
| T3 | Zero available credit. |
| T4 | K7's and P11's tables of rounds, and every counter pin, unchanged. |

## Acceptance criteria

1. No reference definition remains.
2. No pinned record, counter or audit entry changes.

## Out of scope

Search order, the preparation, legality, any budget.

## What to report back

`doc/reports/REPORT-S12.md`: the proof's shape; F4's list; any proof that depended on unfolding `pvisit` in a way the shared function made harder. `doc/TRACE.md` section 108 is reserved.
