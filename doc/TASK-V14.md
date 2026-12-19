# Task brief: step V14 (the joint reader: atoms of several terms; the independent-pair mutant; a first page)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md` (its section on B8 and V11), `doc/reports/REPORT-V11.md` (F2, F4), and `doc/DESIGN.md` D34, Q26

## Goal and scope

Step V11's emitter reads an atom with one term on one field of a pair of numbers. Its scratch mutation (T3 of its brief) wasn't run. And the client that shows the milestone imports the reference proofs it is compared with. Three small things.

Parts, in stop order:

- **V14.1** The permanent mutant.
- **V14.2** Atoms of several terms.
- **V14.3** Field decoding through the owner's laws.
- **V14.4** The first page.

You may edit `Cleap/Bridge/PairEnvJoint.lean`, the emitter of `#logic_pair_source`, `Cleap/Std/ProdProjSem.lean` (additions), `Cleap/Bridge/V11Tests.lean` and a new example module. `doc/TASK-G4.md` strengthens `env_core` later; don't change its statement here. `doc/TASK-E8.md` edits `Cleap/Meta/PairGen.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | The mutant | `let p := free; let q := free; atom!(1 ≤ p.1) &> (p, q)`-shaped, against the diagonal query `(p, p)`: a represented result off the diagonal, exhibited from a computed round. Kept in the test tree. It tests the meaning, whatever lemma an emitter fails at. |
| R2 | Several terms | The reader goes by induction on the operand list, at one shared valuation. The key equation stays apart from the truth dependencies (V11's J3). No lemma per number of terms. |
| R3 | Demand | The source demand of every operand is kept, also when the solver later cancels the term or its coefficient is zero. |
| R4 | Decoding | Where the owner has laws for a field's decoding, the reader uses them and not the number-specific lemmas. A type whose holes realise every value isn't assumed to support arithmetic; an atom on such a field is refused by name. |
| R5 | `HoleScalar` | Not renamed here. Its doc comment says what it is: a type whose holes realise every value. |
| R6 | The first page | One module: the query, `#logic_pair_source`, `#logic_derive_claims`, and `#check`s or `example`s of the statements a user reads. It imports no reference or comparison proof. It is in the audit. |
| R7 | Still refused | A pair of pairs on one root in the emitter; a private unknown beside the guard; the alias queries. Each stays a pinned refusal. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| D1 | R1 | Required for V14.1 |
| D2 | R2: the reader pair for an operand list, with V11's single-term pair derived | Required for V14.2 |
| D3 | Generated joint source theorems and claims for the four queries of T2 | Required for V14.2 |

## Tests

| Id | Test |
| --- | --- |
| T1 | R1's mutant; the diagonal query still passes. |
| T2 | Atoms with a repeated field (`p.1 + p.1`), two different fields (`p.1 ≤ p.2`-shaped), opposite coefficients (`p.1 - p.1`), and a zero coefficient. |
| T3 | For the last two: the lifted term still demands the field (R3). A mutant emitter option that drops the cancelled operand fails this test; record the run. |
| T4 | An atom on a field whose type has no arithmetic: refused by name (R4). |
| T5 | V11's tests, unchanged statements. |

## Acceptance criteria

1. `env_core`'s statement is unchanged.
2. Axioms: at most `propext`, `Quot.sound`.
3. The first page builds alone (`lake build` of that module) and is listed in the inventory.

## Out of scope

Public agreement (G4). A rule for a matched pair against a choice. `p.1 =:= p.2`.

## What to report back

`doc/reports/REPORT-V14.md`: what the induction needed of the atom's representation; whether R3 holds by construction or by a check; anything the first page showed to be awkward for a user. `doc/TRACE.md` section 116 is reserved.
