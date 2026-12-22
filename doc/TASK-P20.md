# Task brief: step P20 (the source of a lifted binder)

21 December 2026 (second round) · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` (section 5, P19), and `doc/DESIGN.md` Q24

**Near the root:** yes, and it is the round's one such change: `Cleap/Meta/CaseTree.lean`, `Lift.lean`, `Ext.lean`, `Reason.lean` (350 to 400 modules downstream). **One pull request, selected for landing right after I10**, so that the others are refreshed over it once.

## Goal and scope

P19 names a binder by its coordinate in the lifted form. That tells two binders apart and doesn't tell the reader which binder of the source is meant.

Parts, in stop order:

- **P20.1** An origin for each parameter of a lifted declaration.
- **P20.2** Reasons present it.
- **P20.3** A pilot: origins inside a body.

You may edit the modules above and `MonoTac.lean`, and new tests `Cleap/Bridge/P20Tests.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: REPORT-P19 section 5 (Fable's D17, not delivered), and section 1.3: no source name reaches a stuck site today, and `Fairness.conj.M1.L` has two continuations of one name. Nothing was run for this brief.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | The record | For each parameter of a lifted declaration, where it is created: either the owning source declaration, the binder's path in it and its spelling if it has one; or a generated role (supply, fuel, continuation, captured value) with an ordinal. |
| R2 | Many to one | Several lifted binders may point to one source binder. A lifted binder points to at most one. |
| R3 | Explains, never decides | Erasing every origin leaves the lifted terms, the records' keys, every classification and every pin of a statement as they were. Tested by erasing them. |
| R4 | Identity | Path, not spelling. Renaming a binder changes the presentation and nothing else. |
| R5 | Shown | "the parameter `f` of `rf`" with its coordinate beside it. Without an origin, the coordinate alone, as now. |
| R6 | Inside a body | The pilot covers the lambdas of one connection's walk (keys). Origins are taken before beta reduction. A binder that is dropped, copied or merged has a missing or ambiguous origin, stated as such; one candidate is never chosen silently. |
| R7 | Cost | The time and size of the environment's extension, measured on the whole build. The report gives it. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | Alpha-renaming; shadowing; a generated continuation inserted before a parameter; two parameters of one name. |
| T2 | R3: the whole corpus with origins erased. |
| T3 | P19's T3 fixtures now show source names; the renamed one shows its new name with the same classification. |
| T4 | R6: an argument duplicated by reduction, and one discarded. |
| T5 | Registration and injected failure for each command touched. |

## Acceptance criteria

1. No generated statement changes; a pin moves only with its explanation.
2. One pull request.

## Out of scope

Spans in an editor. Provenance for the certificate trace (`doc/TASK-A6.md` Z7 uses paths of its own).

## What to report back

`doc/reports/REPORT-P20.md`, and the entry `doc/trace/P20.md`: R7's figures; whether the pilot is worth widening; the rebuild set.
