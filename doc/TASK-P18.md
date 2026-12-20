# Task brief: step P18 (why a program has no keys: typed reasons)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` (its section 4, on P17), `doc/reports/REPORT-P17.md`, and `doc/DESIGN.md` Q24, L19

## Goal and scope

Step P17 records, for each program without key consistency, a reason, and tells a generator fault, a resource limit and the fixed-parameter limit apart by their messages. The reasons are strings. And when a later proof form succeeds, the earlier attempt's fault is dropped. This step is small.

Parts, in stop order:

- **P18.1** Reasons as a type, at the source.
- **P18.2** Every attempt kept.
- **P18.3** The record of forms and uses.
- **P18.4** Sharing inside a continuation lambda, if a client exists. **Wanted, not required.**

You may edit `Cleap/Meta/Keys.lean`, the keys part of `Cleap/Meta/Connect.lean`, `KicsLean/KeyShape.lean` (additions), the coverage tool where it reads key facts, and P15's to P17's tests.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| G1 | A type of reasons | An inductive type, constructed where the failure happens: inapplicable (with why), walk failure (with the construct), no key lemmas for a type (with the type), generator fault, resource limit, fixed-parameter limit, and whatever else P17's table has. Messages are rendered from it. No check parses a message. |
| G2 | Attempts | The record keeps every proof form tried, in order, each with its outcome. A fault or resource limit in an earlier attempt stays visible when a later form succeeds. |
| G3 | Forms and uses | The record says which form succeeded, what the caller owes, and whether any client instantiates the future-frame form at a proper extension. An implication that holds vacuously, and a generalisation no client uses, are recorded as two different facts. |
| G4 | Not compulsory | The stronger, future-frame hypothesis isn't required of callers. The captured form stays as tested infrastructure. The free-region control stays. |
| G5 | Fixtures | An entry that is a test fixture is marked as one. A change in counts caused by fixtures is never described as a regression. |
| G6 | Lambdas | Only if a concrete generated client needs sharing inside a continuation lambda: captured frame facts are carried by monotonicity; a producer local to the body is allocated at each application. Without a client, the step ends at P18.3 and says so. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | For G6, if reached: generated key consistency for a lambda applied twice, with one producer captured outside it and one created inside | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | Each constructor of G1 reached by a fixture or an existing program; the dependent class is still recomputed, not stored. |
| T2 | A program whose first form hits an injected fault and whose second form succeeds: keys are generated, and the record shows the fault (G2). |
| T3 | G3: one program with a vacuous future-frame obligation, one with a real extension. |
| T4 | For G6, if reached: the outer producer is shared across the two applications, the inner one is fresh at each. |
| T5 | `twinOne`, `twinTwo`, and the raw term with one key and two payloads: unchanged. |

## Acceptance criteria

1. No statement of P12 to P17 that a client uses changes.
2. No checked-in text states the number of programs without keys.
3. No test or check matches on the text of a reason.

## Out of scope

Lists and polymorphic groups. A proof of the lifter invariant.

## What to report back

`doc/reports/REPORT-P18.md`, and the entry `doc/trace/P18.md`: the type of reasons; whether a client for G6 exists.
