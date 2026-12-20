# Task brief: step A1 (absence by inversion: a library of rules; bounds with false and intervals)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its decisions on NEG4.3 and NEG4.4, and step 2 of its order), `doc/reports/REPORT-NEG4.md` (F3, F4), `doc/NEGATION.md`, and `doc/DESIGN.md` D43

## Goal and scope

The absence library has two rules: a false atom at the head, on number variables or on the first field of a pair. The bound language can't say "false" or "between". This step adds the rules a query with a private unknown needs, and the bounds an equality needs.

Parts, in stop order:

- **A1.1** Failure, choice, joint guards.
- **A1.2** A private binding: exclusion for every admissible witness.
- **A1.3** Cases on the input; total pairs.
- **A1.4** Bounds: false, intervals, equality.

New modules for the rules (`Cleap/Bridge/AbsRules.lean` or similar), which import `Cleap/Bridge/NEG4Absence.lean`; `Cleap/Bridge/NEG4Atom.lean` and `Cleap/Bridge/NEG3Complement.lean` for the bounds. `doc/TASK-R1.md` edits `NEG4Absence.lean` to index the rules by name: new rules here are stated in the indexed form from the start (`AbsRuleN` if R1 has merged; otherwise a local indexed relation with a note), and whichever merges second merges `main` first.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0: no `y` has `1 ≤ y ∧ y ≤ 0`, each conjunct alone is satisfiable, and `1 ≤ y ∧ y ≤ 1` is satisfiable; no `x` has `2 * x = 3`; `2 * x = 4 ↔ x = 2`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| L1 | Each rule | An inversion lemma on the source derivation, with its exclusion theorem (`excl`) and its invariance under public agreement. No rule enumerates outputs. |
| L2 | Failure | `fail` has no total result. |
| L3 | Choice | A choice is absent when both alternatives are. One alternative isn't enough; a test shows it. |
| L4 | Joint guards | A guard whose atoms are jointly unsatisfiable at the input, where no single atom is false. |
| L5 | A private binding | `let y := free; body` is absent when `body` is absent for **every** admissible value of `y`. The rule's premise is a universal, discharged by a checked procedure on the atoms (L10's bounds), never by enumeration. |
| L6 | Totality | Stated as a premise wherever it is used. A pair with a failing component has no **total** result and may have partial observations; the rule for pairs says "total" in its statement. |
| L7 | Cases on the input | A `match` on a public number is absent when the branch selected at the input is. |
| L8 | Bounds | `Lin` gains *false* and *interval*; *true* is the whole natural domain. The complement of an interval may be two alternatives; the complement's type allows that. |
| L9 | Equality | `c * x = d` translates to a singleton or to false. A non-numeral operand is refused by name. |
| L10 | Decoding | `toLin_truth_xAt`'s decoding premise stays on every new case. A read that fails to decode isn't a read of zero. Cancellation is applied only after operand demand and definedness are kept. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | L2, L3, L4, each with `excl` and invariance | Required for A1.1 |
| C2 | L5, with `excl` | Required for A1.2 |
| C3 | Absence at every input of `let y := free; atom!(1 ≤ y) &> atom!(y ≤ 0) &> body`, for a body with an unbounded generator | Required for A1.2 |
| C4 | L6, L7 | Required for A1.3 |
| C5 | L8, L9: translation with meaning kept, both directions on the fragment; complement correct | Required for A1.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | C3's neighbour `1 ≤ y ∧ y ≤ 1`: not absent; the rule's premise fails, and the result `y = 1` is exhibited. |
| T2 | A choice with one absent alternative: not absent. |
| T3 | A pair with a failing second component: no total result (absent as a total request); a partial observation exists, as a theorem. |
| T4 | `2 * x = 3` (false), `2 * x = 4` (singleton 2), an equality at endpoint zero, and a non-numeral operand (refused). |
| T5 | A signed atom whose cancellation would drop a partial operand: the translation keeps the demand or refuses (L10). |
| T6 | NEG4's and G4's absence tests, unchanged. |

## Acceptance criteria

1. No classical axiom; NEG4's axiom pins unchanged.
2. `doc/NEGATION.md` isn't edited; the report proposes the list of rules for it.

## Out of scope

A generated request for these rules (it follows R1). General linear stores with several variables. Disequality.

## What to report back

`doc/reports/REPORT-A1.md`. Design findings matter most: what procedure discharges L5's universal and how far it reaches; where totality had to be assumed; which rule the next query will want. `doc/TRACE.md` section 123 is reserved.
