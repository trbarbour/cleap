# Task brief: step S6 (prototype of posting through an alias)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B3-K3-P3-S5.md` (S5, D39 and D41, and item 4 of its order), `doc/reports/REPORT-S5.md` (F3, F4), `doc/reports/REPORT-S4.md` (F1), and `doc/DESIGN.md` D36, D37, D41, L14, L17, L19, Q27

## Goal and scope

The derivation of step S5 keeps the decision map free of aliases: a term whose probe never meets an assumption never aliases (`NoAssume`, `DInv.noAlias`), and legality has no rule for a bind guard. So every query that unifies is declined, and `t6` keeps a root check evaluated at fuel 0. An atom on a field whose parent is aliased is refused at run time today, though its meaning is fine (REPORT-S4 F1).

This step is a prototype, by hand, on terms of the reference types. It finds the invariant under which a post through an alias is admitted, stored and replayed correctly, before the legality walk or the store are changed for generated code. Q27 states the plan; this brief fixes the first slice.

Parts, in stop order:

- **S6.0** Pin today's behaviour on the test matrix.
- **S6.1** Canonical representatives: the lookup, and its three laws.
- **S6.2** Admission through representatives; the branch invariant.
- **S6.3** The store: raw payloads kept, their interpretation stable.
- **S6.4** The matrix, as theorems about represented assignments.

Four tasks run beside this one (`doc/TASK-V4.md`, `doc/TASK-B4.md`, `doc/TASK-K4.md`, `doc/TASK-P4.md`); none edits the branch or store modules.

You may add modules under `KicsLean/` beside `Legal.lean`, `Branch.lean`, `BranchSearch.lean` and `ExactStore.lean`, and add tests. This is a prototype: **don't change** `refsOK`, `bchildren`, `Branch.Valid`, `exactStore` or `LegalS` in place. Define the alias-aware forms beside them, prove their laws, and prove that they agree with the present ones on alias-free maps. The switch is a later step, decided from this one's report.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | Representatives | `canon D i`: follow alias decisions from `i`, and for a field take the field of its parent's representative. Three laws: the lookup ends (maps from the search are acyclic; say which invariant gives that, since the store proof didn't need it); it keeps the type code; under any valuation that satisfies the map, `i` and its representative have the same value. |
| X2 | Locate, don't create | A field is admissible when the representative of its parent carries a constructor decision with that field. Aliasing a parent to an opened ID locates that decision. Aliasing two unopened parents creates none. |
| X3 | Raw payloads | The log keeps the payload as posted. Key consistency compares raw payloads, so a guard never clashes with itself because a representative changed between two probes. |
| X4 | Interpretation | The store reads a logged reference through its representative **at the time the store is built**. Prove that the set of assignments a log denotes is unchanged when a later alias changes representatives, for the posts already in the log. Duplicate elimination, column order and replay of a certificate are covered by the same statement, or each by its own. |
| X5 | Not in the solver | A substitution inside the solver (as K3's later propagation of unit equalities) can't stand in for this: it is an invariant of the branch. |
| X6 | What is compared | Represented assignments projected to the public roots, with internal columns free to be renamed. Not equality of stores. |
| X7 | Agreement | On a map with no alias, the alias-aware admission, validity and store equal the present ones. So everything proved in S4 and S5 is the special case. |

## The test matrix

Two number roots `x` and `y`, each possibly opened as a successor, and an atom on a field.

| Case | Setup | Expected |
| --- | --- | --- |
| M1 | `x` opened, `x` aliased to `y`, post on `y.0` | Admitted through `x`'s decision; the store relates the column to `x.0` |
| M2 | As M1 with the alias in the other orientation | The same represented assignments on the public roots |
| M3 | Post on `x.0`, then alias `x` and `y` | The earlier post keeps its meaning; a model of the new store restricts to one of the old |
| M4 | Alias first, then the same post | The same represented assignments as M3 |
| M5 | Neither opened, aliased, post on `y.0` | Refused: no decision to locate |
| M6 | A shared guard posted, then an alias, then the same guard probed again | No clash; one log entry |
| M7 | `t6`'s shape: `x =:= succ y`, then an atom on `x`, and one on `x.0` | Both admitted; the second is the case S4 found refused |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| R1 | The three laws of `canon` (X1) | Required for S6.1 |
| R2 | Alias-aware admission implies the reference decodes as a number under every valuation that satisfies the branch | Required for S6.2 |
| R3 | An alias-aware `Valid`, preserved by the alias-aware children, with X7's agreement | Required for S6.2 |
| R4 | The store built through representatives is sound and complete for the branch, as `exactStore_sound` and its converse are for the present one, and exists for every valid branch | Required for S6.3 |
| R5 | Stability (X4) | Required for S6.3 |
| R6 | M1 to M7, each as a statement about represented assignments or a refusal | Required for S6.4 |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] S6.0: the seven cases as they behave today. S6.1: R1. S6.2: R2, R3. S6.3: R4, R5. S6.4: R6.
- [ ] No definition of the search or the store is changed in place.
- [ ] `doc/TRACE.md` gains section 66. `doc/reports/REPORT-S6.md` is added.

## Out of scope

- Changing the search, the store or the legality walk for generated code.
- Fields of a pair. The report says what M1 to M7 would need for a number field of a pair; that is the joint step with `doc/TASK-P4.md`.
- Giving atoms scope and type clauses in goodness and typing (D39). Worth doing later; it doesn't remove the legality proof.
- Sums, where a field's type needs the constructor (Q21).

## What to report back

In `doc/reports/REPORT-S6.md`: the status of each criterion and theorem; **design findings** against Q27, D36, D41 and X1–X7, with evidence (this matters most). In particular: which invariant makes `canon` end, and whether the search maintains it; whether representatives should be computed at admission, at store construction, or both; what the switch would change in `Branch.Valid` and the store interface, together; and whether `t6` could then drop its fuel-0 root check. Don't edit `doc/DESIGN.md`; propose changes in the report.
