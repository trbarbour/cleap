# Task brief: step V19 (records for unnamed function values; what would retire a refusal)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` (its section 5, on V18), `doc/reports/REPORT-V18.md` (on pull request 254), and `doc/DESIGN.md` Q25

## Goal and scope

**Start this step when step I6 has merged pull request 254.**

Step V18's validator compared 480 lifted bodies with their records; 45 had no record, mostly where a function value has no name. Agreement among the rest isn't coverage. And production's refusal of a shared recursive supply (the check called G3 in V18's report) can't be retired on the validator's word.

Parts, in stop order:

- **V19.1** "No record" as its own outcome.
- **V19.2** Records for function values without a name.
- **V19.3** The comparison repeated.
- **V19.4** The two properties, stated; proved for one shape.

You may edit `Cleap/Bridge/Regions.lean`, `Cleap/Meta/PairTarget.lean`, `Cleap/Meta/Lift.lean` and `Cleap/Meta/CaseTree.lean` (emission only), and V18's test modules. No other brief edits these.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | Three outcomes | Validated, failed validation, no record. Counted and pinned apart, per module. |
| J2 | A `let`-bound function | The emission tracks a binding identity for it, as for a named one. |
| J3 | A chosen function | The alternatives are recorded; a use of the choice is a use of one of them, with the choice's identity kept. |
| J4 | A returned function | A checked summary of the returned value, tied to the body that returns it. |
| J5 | An unknown receiver | Where the receiver really isn't known: a contract supplied at the use, or the conservative route. Never a guessed record. |
| J6 | The corpus | `List.foldl`, `RegressFuns.foldl` and `Admissible.apps` are compared again; the stored-lambda case stays. |
| J7 | Property one | Distinct invocations on a feasible path receive disjoint fresh regions after rebasing. |
| J8 | Property two | A matcher invokes at most one relevant continuation on a feasible path, and that continuation itself respects the region contract. A declaration that a consumer is a matcher proves neither property. |
| J9 | Retirement | Not in this step. J7 and J8 are stated in general and proved for one shape; the report lists what remains before the refusal could go. Production stays authoritative. |
| J10 | Unchanged | The hash as a staleness check; one writer per record; the comparison with the actual body; identity apart from extensional equality. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| D1 | J7, for the one-recursive-call shape | Required for V19.4 |
| D2 | J8, for the case-tree matcher on numbers | Required for V19.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | A body with no record: outcome "no record", not a failure. |
| T2 | J2 to J4, one fixture each, validated. J5: refused without a contract, accepted with a correct one, refused with a wrong one. |
| T3 | J6's three, with their outcomes before and after. |
| T4 | A continuation duplicated within one alternative: J8 fails. Two mutually exclusive alternatives that each call it once: J8 holds. |
| T5 | V18's regressions and I6's four forwarding refusals, unchanged. |

## Acceptance criteria

1. No production verdict changes.
2. The count of bodies with no record is reported with its causes, and isn't pinned as a total.
3. Axioms unchanged.

## Out of scope

Retiring a production check. Two recursive calls in the model. Origins in the keys walk.

## What to report back

`doc/reports/REPORT-V19.md`, and the entry `doc/trace/V19.md`: what still has no record and why; what J7 and J8 need beyond the one shape.
