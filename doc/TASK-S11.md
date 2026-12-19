# Task brief: step S11 (one preparation per visited post)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md` (its section on S10), `doc/reports/REPORT-S10.md` (F4), and `doc/DESIGN.md` D36, Q27

## Goal and scope

Since step S10, `bvisit` (`KicsLean/BranchSearch.lean`) reaches `preparePost` by two paths in its post case. Astra approved computing it once. This step does that and proves that nothing observable changed. It is small, and it is the only step that edits the search loop.

Parts, in stop order:

- **S11.1** The new definition beside the old.
- **S11.2** Equality of the whole result.
- **S11.3** The loop.
- **S11.4** The old definition retired.

You may edit `KicsLean/BranchSearch.lean` and the modules that prove facts about `bvisit`. `doc/TASK-P12.md` edits the demand bound and the generators; don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| U1 | Reference | The present `bvisit` is kept under a new name until S11.2 is proved, then removed. |
| U2 | What equality covers | The whole returned pair: children in order, the result, and within it the refusal and its order relative to other outcomes, flags and counts. Not a projection of it. |
| U3 | What is not claimed | Equal results say nothing about how often anything was evaluated. A saving is claimed only with a measurement, and none is required. |
| U4 | Budgets | Unchanged: no bound, fee or schedule fact changes its statement. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| W1 | `bvisit t b r = bvisitRef t b r` for every term, branch and result | Required for S11.2 |
| W2 | The same for one round and for the staged search, by rewriting | Required for S11.3 |
| W3 | Every theorem that mentioned `bvisit` keeps its statement | Required |

## Tests

| Id | Test |
| --- | --- |
| T1 | A post whose preparation refuses, one that opens a parent, one on a dead branch: equal results by `decide` or `#guard`, before W1. |
| T2 | P11's and S10's tables of rounds, unchanged. |

## Acceptance criteria

1. `bvisitRef` is gone at the end.
2. No pinned record or audit entry changes other than by the removed name.

## Out of scope

Any change of search order, of the preparation itself, or of legality.

## What to report back

`doc/reports/REPORT-S11.md`: the proof's shape, and any place where the two paths could have differed and didn't. `doc/TRACE.md` section 101 is reserved.
