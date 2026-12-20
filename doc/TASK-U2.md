# Task brief: step U2 (the readable graph: numerals, and a private unknown)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its section on U1, "Extension estimates"), `doc/reports/REPORT-U1.md` (F1, F2, V5; in pull request 231), and `doc/DESIGN.md` Q26, D41

## Goal and scope

**Start this step when step U1 (pull request 231) has merged.**

Step U1 generates `q.graph_iff` for one fragment: guards of atoms over the inputs, with a result built from the inputs. The next milestone's query has a private unknown and a numeral: public `x`, private `y`, `x ≤ y`, `y ≤ 3`, returning `y`. Its readable graph on total numbers is `x ≤ v ∧ v ≤ 3`.

Parts, in stop order:

- **U2.1** Numerals in atoms and results.
- **U2.2** Successor on a total operand.
- **U2.3** One private number unknown, as an existential.
- **U2.4** The existential eliminated for bounds on that unknown, by a proved law.
- **U2.5** A case on a total public number. **Wanted, not required.**

You may edit `Cleap/Bridge/GraphRead.lean`, the read step of the graph generators, and U1's test modules. `doc/TASK-E10.md` changes how the read step finds the theorem (a record); whichever merges second merges `main` first. Don't change what any existing generated theorem states.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | The method stays | Evaluation over approximations: `derives_iff_dev` speaks of all approximations below one deterministic value. The recogniser decides where it applies. `dev`'s default bottom case is never used as a reading of unsupported syntax; the recogniser refuses first, by name. |
| D2 | Numerals | A numeral is a complete value of `PD`; one case in the theorem. |
| D3 | Successor | `PD` holds bottom and complete numerals; it can't hold the successor of bottom. So successor is read only on an operand with a totality proof (an input, a numeral, a successor of those), stated as a premise the recogniser discharges. The alternative, extending `PD`, is allowed if cheaper; mapping `succ ⊥` to `⊥` is not, since it loses an observable constructor. A test shows the lost observation. |
| D4 | A private unknown | Not in the evaluator. `free` is never added to `dev`: two distinct total answers refute a single-valued reading. The graph of `let y := free; body` is stated as: there is an approximant `u` with `body` at `u` deriving `v`. |
| D5 | From approximants to numbers | For a total result: an existential over approximants is equivalent to one over natural numbers, proved in two directions. Forward: every admissible approximant used by a total derivation has a total extension, by monotonicity in the environment. Back: a total free value is available. Each direction is a lemma with its premises visible. |
| D6 | Elimination | Only for the shape the milestone needs: the unknown is constrained by bounds against inputs and numerals and is returned. The existential is removed by a proved arithmetic law (`(∃ y, x ≤ y ∧ y ≤ 3 ∧ v = y) ↔ x ≤ v ∧ v ≤ 3`), instantiated by the generator. No general quantifier elimination. Outside the shape: the existential form is the readable graph, and that is said. |
| D7 | Claims | Both claims are restated through the new equivalence, as U1 does. The underlying claims stay exposed. |
| D8 | Names | The readable statement uses the user's binder names where the printer has them. A generated name never selects the binder; the selection does. |
| D9 | Recursion | Out. A recursive invariant stays the user's to supply. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| E1 | D2, D3: the extended `derives_iff_dev` | Required for U2.1, U2.2 |
| E2 | D5, both directions | Required for U2.3 |
| E3 | For the milestone query: generated `q.graph_iff : graph x v ↔ x ≤ v ∧ v ≤ 3` on total numbers, and both claims read through it | Required for U2.4 |
| E4 | For `let y := free; atom!(x ≤ y) &> y` (G5's query): `graph x v ↔ x ≤ v` | Required for U2.4 |
| E5 | A case on a public number: the selected-branch equation, then the readable graph as a statement by cases | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | `succ` applied to a private unknown, or to anything without a totality proof: refused by name. A scratch evaluator that maps `succ ⊥` to `⊥`: a concrete observation (`succ ⊥` as a partial result) that it loses. |
| T2 | A scratch `dev` with a `free` case: refuted by G5's two answers at `x = 2`. |
| T3 | A body with a private unknown outside D6's shape (the unknown in two atoms with different coefficients, say): the existential form is emitted, labelled. |
| T4 | Unsupported syntax in the body: the recogniser refuses, the claims stay over the source term, and no read theorem exists. |
| T5 | U1's tests and the two pages, unchanged. |

## Acceptance criteria

1. Axioms of generated declarations: at most `propext`, `Quot.sound`.
2. No fuel-bounded walk in the reader passes by exhaustion (step E10's rule).
3. The report restates U1's cost estimates against what these cases actually took.

## Out of scope

Choice, failure, recursion, unification in the readable fragment. Two private unknowns. Printing the source text.

## What to report back

`doc/reports/REPORT-U2.md`. Design findings matter most: whether D3 was a premise or a larger `PD`; what D5's forward direction needed of the source semantics; the next shape D6 should take. The trace entry is `doc/trace/U2.md` (it replaces the reservation of TRACE section 132; `doc/CHECKS.md`, integration rules).
