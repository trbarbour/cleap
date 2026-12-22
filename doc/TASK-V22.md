# Task brief: step V22 (a returned function identified by its call; the obligation through a nested selection)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I10-V21-A6-G11-M5-P20-E14.md` (section 2, V21), and `doc/DESIGN.md` Q25

**Near the root:** `Cleap/Meta/PairTarget.lean`, the validator's part. `doc/TASK-A7.md` edits the table and the prediction: land one, then refresh the other.

## Goal and scope

V21 proved what G3 protects for `List.filter` and found where the trust sits: in the reading that ties occurrences to a unit. This step extends the obligation to a second class, in comparison mode, and writes down the boundary that a change of production would have to move.

Parts, in stop order:

- **V22.1** A returned function's identity is its call.
- **V22.2** `zipWith`: one path judgement through a nested selection.
- **V22.3** The trusted boundary, documented.
- **V22.4** A design note: occurrences written by the lifter.

You may edit the validator's part of `PairTarget.lean`, `Cleap/Bridge/V21*.lean`, `V20G3Class.lean`, and new `Cleap/Bridge/V22*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read, at `0ed84b2`: REPORT-V21, `V21Occ`, `V21Twin`, `V21ListCase`, `V21Arrows`. Nothing was run for this brief. The report states that a `ret` base names the callee and not the call, that `shared_erases_twice` holds by `rfl`, and that `ListCase` covers the matcher and not the recursion around it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Identity of a returned function | Statically, the unit and the structural place of the call in it. Dynamically, that with the environment of the invocation. Forwarding keeps the argument's identity: two calls that return one argument give one function, and one call's result used twice is one function. A fresh identity for each return would break sharing. |
| W2 | A path through a nested selection | One judgement carries the outer list's arm, the inner list's arm, and both supplies that the head's two-arrow function is given. Two alternatives of one selection are never on one path; two calls on one path are never excused as alternatives. |
| W3 | Actual demand | The tests follow the source's order of inspection, read from the matcher: an empty first list with a failing second one has a result exactly if the compiled match doesn't inspect the second there. |
| W4 | The boundary, in writing | A page beside the code: what the kernel proves (about supplied data); what the readers assert (that the data are the unit's, its other arms, its matcher, its fuel level); what the comparison repeats, and why repeating one reader finds stale data and not an omission of the reader; and what in the table of operations the reading doesn't compare. |
| W5 | The design note | A typed representation written by the lifter before any reduction: binding a result, invoking a delayed computation, selecting a continuation, giving a supply; its interpretation; the unit generated from it; the present reader kept as the second opinion; what stays trusted even then. For the class of `List.filter` only. A note with statements, and no code. |
| W6 | Conditions for a change of production | In the note: one decision procedure with a typed refusal and evidence for the exact unit; it discharges G3 only and runs every other check; it fails closed on a limit, an unknown operation or a mismatch. A body that fails G3 and another check still shows the other. |
| W7 | Mode | Comparison. Production refuses what it refused. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | For `zipWith`: the obligation of V21 (one occurrence for each supply on a path; disjoint supplies; adequacy). |
| H2 | Instantiation at a call: composition through forwarding, for two calls of one callee with different arguments. |

## Tests

| Id | Test |
| --- | --- |
| T1 | W1: two calls returning one argument; one result used twice; two calls returning different closures; a partial application with a captured prefix. |
| T2 | `zipWith`: an empty first list and a failing second; an empty second list and a head operation that fails; a shared choice in both lists. |
| T3 | A mutant that swaps the two arrows' supplies and keeps the right tail: refused. |
| T4 | A change to the table of operations that keeps the skeleton of occurrences: what the comparison says, recorded in W4. |
| T5 | The census before and after, each change explained. |

## Acceptance criteria

1. No production check changes.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

Building W5. Switching production. Polymorphic returned binders, unless W1 makes them readable.

## What to report back

`doc/reports/REPORT-V22.md`, and the entry `doc/trace/V22.md`: what W2 needed beyond `ListCase`; the note's open questions for Tim.
