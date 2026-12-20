# Task brief: step P15 (the programs without keys: classified, and one root cause removed)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its section on P14), `doc/reports/REPORT-P14.md` (F3, F4), and `doc/DESIGN.md` Q24, L19

## Goal and scope

Step P14 counted, at its build, the generated programs that have no key consistency: 54 walk failures, 9 incomplete group proofs, 45 callers of those, 56 with a type that has no key lemmas, and 76 queries with no supply. The lifter invariant ("a generated program is never rejected") is open, and these are the cases it would have to cover. This step sorts them and removes the largest cause. It doesn't try to prove the invariant.

Parts, in stop order:

- **P15.1** The inventory, dated and in three classes.
- **P15.2** The twin-producer test.
- **P15.3** One root cause removed.
- **P15.4** A continuation that needs the extended frame, if one exists.

You may edit `Cleap/Meta/Keys.lean`, the keys part of `Cleap/Meta/Connect.lean`, `KicsLean/KeyShape.lean` (additions), `Cleap/Bridge/P12Tests.lean` and a new test module. `doc/TASK-V16.md` records origins in the lift and doesn't change the walk.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | Three classes | *Inapplicable*: nothing is owed (a query with no supply). *Missing proof*: the walk or a type's lemmas don't reach it. *Dependent*: it fails only because something it calls has none. The inventory is a generated, pinned table with the revision it was taken at. |
| X2 | What a gap means | A program in the second or third class is neither known consistent nor known inconsistent. No message, comment or report says "cannot be lifted" or "rejected" of it. |
| X3 | Which cause | The one with the most dependents. From P14's F4 the candidates are the tier-2 rigid functions' walk failures and the types without key lemmas (nested pairs, function lists, a pair-of-pair scrutinee). Choose by count, record the count before and after, by class. |
| X4 | Heuristic and licence | Recognising one closed subterm after inlining finds a shared producer; it is a search heuristic. The proof it finds is checked by the kernel against the actual term, so two identical-looking producers at distinct sites must end with disjoint regions and two posts, never one shared payload. P15.2 tests exactly that. |
| X5 | Continuations | A continuation's key hypothesis is stated at the frame where it was introduced. If P15.3's cause, or any inventory entry, needs it at an extended frame: exhibit that program, and prove a local lemma that quantifies the hypothesis over every compatible extension. Generated signatures change only if that lemma isn't enough, and then the report says why. If no such program exists, say so and stop. |
| X6 | K4 | Stays open. The report restates the sketch of P13's F2 against the classified inventory: which class would falsify it. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | Generated key consistency for the programs of the chosen cause | Required for P15.3 |
| H2 | X5's local lemma, if a program needs it | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | The inventory table, pinned, with its three classes summing to the total. |
| T2 | A value bound once and read twice; and two separately written, identical-looking producers each passed to the same callee: the first shares one payload under `KeyS.share`, the second gets disjoint regions. A mutant walk that treats the second as shared must fail in the kernel; record the run. |
| T3 | The raw term with one key and two payloads: still refused. |
| T4 | Before and after counts for the chosen cause and its dependents. |

## Acceptance criteria

1. No statement of P12, P13 or P14 changes.
2. The owner scan and the contract check pass.
3. Pins move only by counts, each explained.

## Out of scope

A proof of the lifter invariant. Higher-order callees. Reading origins emitted by the lift (after `doc/TASK-V16.md`).

## What to report back

`doc/reports/REPORT-P15.md`: the classified table; the cause chosen and why; whether X5's program exists. `doc/TRACE.md` section 128 is reserved.
