# Task brief: step P21 (a match's continuation named by its alternative)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I10-V21-A6-G11-M5-P20-E14.md` (section 6, P20), and `doc/DESIGN.md` Q24

**Near the root:** yes, and it is the round's one such change: `Cleap/Meta/CaseTree.lean`, `Ext.lean`, `Reason.lean`, `MonoTac.lean` (390 to 430 modules downstream). **One pull request, taken right after I11**, before the others are refreshed.

## Goal and scope

After P20 a reason about a binder names its source. For 71 of the 89 such reasons in the tree the binder is a match's continuation, and the reason says "generated continuation 0 of `f`".

Parts, in stop order:

- **P21.1** The alternative recorded where the continuation is made.
- **P21.2** Reasons present it.

You may edit the modules above, `Lift.lean`, and new `Cleap/Bridge/P21Tests.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: REPORT-P20 sections 3 and 8. Run on `main` at `0ed84b2`: `#check` on the matcher that the lifter makes for `match y with | 0 => … | succ 0 => … | succ (succ w) => …` shows three continuations, `Unit → N.L`, `Unit → N.L`, `N.L → N.L`; so one generated alternative answers to a path of two decisions there.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | The record | For a continuation: the source match (declaration and position), the number of the alternative and its pattern as a path of constructors, outermost first. One alternative may stand for several nested decisions. |
| R2 | No answer is an answer | Where the correspondence isn't one alternative (Lean merged or split them), the reason names the enclosing match and the coordinate, and says that the alternative is ambiguous. |
| R3 | Shown | "the branch `succ (succ w)` of the match in `f`", with the coordinate beside it. Variables are shown as the source spells them and identify nothing. |
| R4 | Explains, never decides | P20's R3: erased, everything but the shown text is the same file. |
| R5 | Two identities | A reason's coordinate identifies the binder in the lifted statement; the position identifies its origin in this revision only. The documentation of the extension says so. |
| R6 | The pilot inside bodies | Unchanged. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | A two-way and a three-way match, a nested one, a match with a wildcard, one whose alternatives Lean merges. |
| T2 | Renaming the pattern variables changes the shown text only. |
| T3 | P20's comparison, with the new origins erased. |
| T4 | The table of P20 section 3 again: how many of the 71 now name an alternative. |

## Acceptance criteria

1. No generated statement changes; each moved pin is explained.
2. One pull request.

## Out of scope

Widening the pilot. Editor spans.

## What to report back

`doc/reports/REPORT-P21.md`, and the entry `doc/trace/P21.md`: T4's table; the ambiguous cases; the rebuild set.
