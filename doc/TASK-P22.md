# Task brief: step P22 (two records the lifter keeps: a returned function's call, a match's scrutinee)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` (sections 2 and 3), and `doc/DESIGN.md` Q24, Q25

**Near the root:** yes, and it is the round's one such change: `Cleap/Meta/CaseTree.lean`, `Lift.lean`, `PairTarget.lean`, `Reason.lean`. **One pull request, taken right after I12**, before the others are refreshed.

## Goal and scope

Two facts are known where the lifter works and are guessed or computed again elsewhere. A returned function is recorded by the name of its callee, though two calls of one callee return two functions (V22). A reason about a match's branch names the function and the position, and where a function has several matches that is hard to find (P21).

Parts, in stop order:

- **P22.1** A returned function's record names its call.
- **P22.2** Reasons show the scrutinee, and which match it is.

You may edit the modules above, `Ext.lean`, and new `Cleap/Bridge/P22Tests.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read at `6b8d971`: `FnBaseRec.ret (lift : Name)` in `CaseTree.lean` is written by `Lift.lean` in two places and read by the validator in `PairTarget.lean` in five; V22 computes the call beside it (`V22CallRead`). `SourceMatch` has the declaration and the position of a match, and its text is made in one place in `Ext.lean`. So both parts are one field and its readers.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | The call | `FnBaseRec.ret` carries the callee and the occurrence of the call: the unit and the structural place in its body before any reduction, by the same scheme as V22. Not a counter that a change elsewhere in the body would move. |
| R2 | What is compared | The validator compares the call as well as the site and the arrow. Two calls with one callee are two functions; one call's result used twice is one. |
| R3 | A forwarded argument | A function that comes back unchanged keeps the origin it had. Two calls that return one argument give one function. The record doesn't name a call where the origin is an argument. |
| R4 | The second opinion | `V22CallRead` stays, as the independent reading. A disagreement is a refusal by the validator that names both. |
| R5 | The scrutinee | A continuation's reason shows the scrutinee's text as the source writes it, the position, and the match's ordinal among those of its declaration where more than one has that text: "the branch `succ w` of the second match on `y` in `f`". |
| R6 | Identity | The scrutinee's text and the ordinal are shown and decide nothing. A binder is identified by its coordinate, as P21's R5 says. The set of alternatives stays a set: a continuation may stand for several. |
| R7 | Macros | Two matches made by one macro may have one position. The reason then says that the position is shared, and doesn't choose. |
| R8 | Erased | With the new text erased, every generated declaration is the same (P20's R3). R2 is the only part that may change a verdict. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | Two calls of one callee whose results are exchanged: refused now, and accepted by the validator before this step. Name the fixture that shows it, or say that no program reaches it. |
| T2 | One call's result used at two sites; two calls that return one argument; a call under a selection in each arm. |
| T3 | Two matches on one variable in one function; two on the same text at different variables; nested; two made by one macro. |
| T4 | Renaming variables changes the shown text only. P20's comparison, with both fields erased. |
| T5 | Every unit of the tree: the lifter's record and `V22CallRead` agree. The number of returned functions compared is printed. |

## Acceptance criteria

1. No generated statement changes; each moved pin is explained.
2. Any program refused now and accepted before is named.
3. One pull request.

## Out of scope

Occurrences written by the lifter (`doc/TASK-V23.md`). Origins inside bodies beyond the pilot. Editor spans.

## What to report back

`doc/reports/REPORT-P22.md`, and the entry `doc/trace/P22.md`: T1 and T5; how many reasons now name one match; the rebuild set.
