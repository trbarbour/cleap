# Task brief: step S8 (prototype: a number field of a pair under a constraint)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V5-V6-B5-P5-S7.md` (S7, proposal 5 and the joint test), `doc/reports/REPORT-S7.md` (F7), `doc/reports/REPORT-P5.md` (F7), and `doc/DESIGN.md` D36, D41, L14, L17, Q24, Q27

## Goal and scope

Two lines of work meet here, and neither covers the meeting point. Step P5 gives a pair a joint instance under the completion of its decisions (`smodel Γ D`). Step S7 gives a branch a checked model of its store, expanded to the raw columns. A pair that returns one number `x` twice under `x ≥ 1` needs both at once: one valuation that satisfies the decisions and the log, matches the certificate, and decodes both fields to the same positive number. A witness from P5 and a model chosen independently by S7 don't give that conjunction.

Astra separates two questions that "atoms on products" had run together:

- **A number projection**, such as `p.0`: a number-typed reference whose parent is a pair. It needs a live parent, a justified field step, a number type and agreement through aliases, and a column only when demanded.
- **A pair-valued operand**: it has no linear meaning of its own. It isn't flattened into its number leaves.

## What was checked before this brief

On Lean 4.25.0 at `e3636c4`.

```lean
def ge1 (i : ID) : LinAtom := ⟨[(i, -1)], 1, .le⟩            -- i ≥ 1
theorem completion_misses : (ge1 x).truth (smodel S6ctx []) = false := by decide   -- no axioms
```

So the completion of the decisions alone gives the undecided number root zero and violates the atom. And with one pair root `p` of two numbers:

| Reference | Map | Admitted today (`refsOK`) |
| --- | --- | --- |
| `p.0` | `p` opened | yes |
| `p.0` | `p` unopened | no |
| `p` itself | `p` opened | no |

The field's type code is already a number, through the parent's. So an opened parent needs nothing new for admission; the unopened parent and the joint valuation are the work.

Parts, in stop order:

- **S8.0** Pin the table and the completion.
- **S8.1** The joint test, by hand.
- **S8.2** The lemma it rests on: typed completion keeps the pinned columns.
- **S8.3** Through an alias; with a contradiction.
- **S8.4** A projection of an unopened pair.
- **S8.5** A pair-valued operand stays refused, with its reason.

This is a prototype, by hand, beside the search. Five tasks run beside or after it: `doc/TASK-P6.md` edits the branch search and its interfaces; `doc/TASK-B6.md`, `doc/TASK-V7.md`, `doc/TASK-P7.md` and `doc/TASK-E3.md` don't touch them.

You may add modules under `Cleap/Std/` and `KicsLean/` and add tests. **Don't change** admission, validity, the store, the search or any class. Define what you need beside them, and prove agreement with the present definitions where both apply.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | What is required | **One** coherent, well-typed valuation that satisfies the decisions, makes the raw log true, satisfies `ModelCert` at the raw columns for the expanded model, and gives the pair value a joint instance. Stated as one existential, for a valid branch and a checked model of its store. |
| X2 | How it is built | From the checked model of the store: the joint model of the map pinned to the solver's numbers, which the scalar search already uses, then completed by type. The proof obligation is that typed completion keeps every pinned column, a field of a pair included. Not from `smodel Γ D` and a separate model. |
| X3 | The joint test | The pair value with one number hole `x` in both fields, on a branch whose log holds `x ≥ 1`. Both fields decode to the same number, and it is at least one. |
| X4 | Variants | The two fields as `x` and `y` with `x` aliased to `y`, and the atom on either. And the log with `x ≥ 1` and `x ≤ 0`: the store is refuted, and no valuation of X1 exists, proved. |
| X5 | A projection of an unopened pair | A pair type has one constructor, so a field step is justified by the type when the parent is live: there is a live path to the parent, and the store gets the constructor's binding for it. A constructor at a descendant type doesn't make an unreachable ancestor live. Define this admission beside the present one, prove the reading law (the reference decodes as a number under every valuation that satisfies the branch), and prove agreement where the parent is opened. |
| X6 | Columns | Only for number references that an atom demands. No column per leaf of a pair by default. |
| X7 | A pair-valued operand | Refused, and that is the design: a linear atom relates numbers. A structural equality or a componentwise relation on pairs would be a relation of its own, with its own demand, and is not defined here. |
| X8 | Dead products | A pair below an alternative that wasn't selected is not live; a projection of it is refused under X5 too. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| Z1 | `completion_misses`, and the table above | Required, pinned |
| Z2 | X3: the one valuation of X1, for a model of the store | Required for S8.1 |
| Z3 | The lemma of X2, for a valid branch, a typed value of pair type and a checked model: the pinned model completed by type is coherent, well-typed, satisfies the map and the log, reads each pinned column as the model does, and gives a joint instance | Required for S8.2 |
| Z4 | X4 through the alias, in both orientations: the same represented pairs on the public roots | Required for S8.3 |
| Z5 | X4's contradiction: the canonical store has no model, and no valuation satisfies the branch | Required for S8.3 |
| Z6 | X5's admission: the reading law, and agreement with the present check for an opened parent | Required for S8.4 |
| Z7 | For a pair root `p` unopened with `p.0 ≥ 1` posted: a store through X5, a model, and the valuation of X1, with `p` decoding to a pair whose first field is at least one | Required for S8.4 |
| Z8 | X8: a projection of a pair below an unselected alternative is refused by X5 | Required for S8.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | The witness's raw vector for X3 with the atom posted through both fields | Both raw entries equal, and at least one |
| I2 | X3 with a solver model that gives `x` the value three | Both fields decode to three, not to a default |
| I3 | A pair of a number and a pair of numbers, with an atom on the inner first field | Z3 applies through the nesting |
| I4 | Steps P5 and S7's pinned tests | Unchanged |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] S8.0: Z1. S8.1: Z2, I1, I2. S8.2: Z3, I3.
- [ ] S8.3: Z4, Z5. S8.4: Z6 to Z8. S8.5: the refusal pinned with its message.
- [ ] No definition of the search, the store or a class changed.
- [ ] `doc/TRACE.md` gains section 78. `doc/reports/REPORT-S8.md` is added.

## Out of scope

- A branch search for pair programs (`doc/TASK-P6.md`), and generated legality for projections.
- A relation on pairs (X7).
- Sums, where a field's type needs the constructor (Q21).

## What to report back

In `doc/reports/REPORT-S8.md`: the status of each criterion and theorem; **design findings** against D36, Q24, Q27 and X1–X8, with evidence (this matters most). In particular: the hypotheses Z3 needed, and whether the scalar pinning lemmas carried over or had to be redone; what X5 costs in the store; whether admission should be by type for every single-constructor parent; and what the search would have to change to use Z3. Don't edit `doc/DESIGN.md`; propose changes in the report.
