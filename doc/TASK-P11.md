# Task brief: step P11 (the milestone: a generated query with a constrained pair result)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md` (its first section, and items 2 and 3 of its order), `doc/reports/REPORT-P8.md`, `doc/reports/REPORT-S9.md` (F8), and `doc/DESIGN.md` D36, D41, L15, L17, L19, L22, Q24, Q26, Q27

## Goal and scope

**Start this step when steps P10 and S10 have merged.** Its last part starts when step V9 has merged too.

Three results stand next to each other. Step P8 returns `(x, x)` under `x ≥ 1` through the witness stream, with atoms on number roots and a derivation by hand. Step S9 posts `p.0 ≥ 1` through an unopened pair and observes zero. Step P9 relates a pair's source to its typed answers. No example is a generated pair constrained through its own projection, and that is what a user would write.

The query of this step:

> a free pair `p` of two numbers, with `p.0 ≥ 1`, returning `p`.

The acceptance test is Astra's. Every observable pair `(k, j)` with `k ≥ 1` is covered at the stated schedule, with `j` unconstrained; one model shows existence only. Then alias the fields and require exactly the diagonal; post again through the alias; add `p.1 ≤ 0` to exclude every witness. The contradictory variant is checked by a source argument as well as by the search, and a cut stays distinguishable from a proof of absence.

Parts, in stop order:

- **P11.0** What the surface, the reader and the lift accept today.
- **P11.1** Legality for pair programs.
- **P11.2** The query, certified, with generated evidence.
- **P11.3** Coverage of every pair it should represent.
- **P11.4** The alias; the second post; the contradiction.
- **P11.5** In a fresh client, in the audit.
- **P11.6** Source, certification and coverage joined for the same program. **After V9.**

`doc/TASK-NEG2.md`, `doc/TASK-V10.md` and `doc/TASK-E5.md` may still be running; none edits the files below.

You may edit the product owner (`Cleap/Std/`), `KicsLean/Legal.lean` and `Cleap/Meta/Legal.lean` (the pair instance and its walk, on step S10's class), the generator's modules for a pair result, the surface where P11.0 finds a refusal that the query needs lifted, and add modules and tests. Don't change a claim statement.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| M1 | Generated means generated | The query is one `@[logic]` declaration. Its lift, context, typing, goodness, bounds, order, key consistency and legality are generated. No derivation, and no lemma about the query, is written by hand. P11.0 lists every refusal on the way; each is lifted in the smallest change, or the step stops there with the refusal pinned and the term built through the lift by hand for the later parts, said plainly. |
| M2 | Legality for pairs | A `LegalProbe` instance for `Prod.L`, in the owner, on step S10's class: the fields' legality, left then right, with a guard above the pair first. |
| M3 | The value and the post | The pair hole in the result and the opened fields are read from one valuation. Certification is `Certified.of_good_typed` at the pair type, with no theorem special to the query; at each witnessed leaf, one valuation satisfies the decisions, the raw log and the certificate and gives the probe's own result a joint instance (`joint_of_leaf`). |
| M4 | Coverage is universal | For every `k ≥ 1` and every `j`: the observation `(k, j)` is covered at the default schedule. A theorem that some `(k, j)` is represented is not the acceptance criterion and isn't registered as coverage. |
| M5 | The specification | The reader's term for the declaration (`source%`), if the reader reads it; otherwise a supplied specification with a view, registered as supplied, with its three facts (D41). The record says which. |
| M6 | Exactly the diagonal | With the fields aliased: every `(k, k)` with `k ≥ 1` is covered, and source soundness excludes every off-diagonal pair and every `(0, 0)`. Two statements. |
| M7 | The second post | An atom posted through the alias after the first: one column in the canonical store, both raw entries equal in the witness, no clash of a key with itself. |
| M8 | The contradiction | With the fields aliased, `p.0 ≥ 1` and `p.1 ≤ 0`. Three statements, apart: the source observes nothing; source soundness, so nothing spurious is represented; and at the default schedule no candidate of any round is witnessed. A round that is cut or has an unresolved leaf is reported as such and proves no absence. |
| M9 | Assumptions shown | The record of each claim names the schedule, its closer and the two facts of the schedule that derived coverage uses. |
| M10 | The join | P11.6 produces `Correct` for the query from one generated source theorem (step V9), certification and coverage, through the claims generator, at the reader's relation or "for this view", as the evidence allows. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | P11.0's list, as pinned messages | Required for P11.0 |
| G2 | `LegalProbe (Prod.L α β)` over legal field types | Required for P11.1 |
| G3 | The query's generated evidence, `Certified`, and M3's valuation at every witnessed candidate, with the first field at least one | Required for P11.2 |
| G4 | M4 | Required for P11.3 |
| G5 | M6: coverage of the diagonal, and source soundness | Required for P11.4 |
| G6 | M7 | Required for P11.4 |
| G7 | M8, three statements | Required for P11.4 |
| G8 | `q.correct` or `q.correct_at`, through the claims generator | Required for P11.6 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | A solver model with `p.0 = 3`, `p.1 = 0` | The witness decodes to `(3, 0)`; both fields from the one valuation |
| I2 | A mutant that posts on `p.1` where the source constrains `p.0` | Source soundness fails, with `(0, 1)` named |
| I3 | A mutant whose result is a fresh pair, not `p` | Coverage still holds for some observations and source soundness fails; the two are reported apart |
| I4 | A schedule with too few nodes for the contradiction's leaf | The round is reported cut; no absence is claimed |
| I5 | A fresh client module that imports the library and the product owner only | The same generated claims, with the same types |
| I6 | The audit's inventory | The client's generated names are audited |
| I7 | The record of the query | Three directions shown apart; schedule, closer and facts named; no hand evidence for the query |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned after merging `main`.
- [ ] P11.0: G1. P11.1: G2. P11.2: G3, I1. P11.3: G4.
- [ ] P11.4: G5 to G7, I2 to I4. P11.5: I5 to I7. P11.6: G8, after V9.
- [ ] No derivation or lemma about the query written by hand, or each one listed as a gap with the refusal that forced it.
- [ ] `doc/TRACE.md` gains section 96. `doc/reports/REPORT-P11.md` is added.

## Out of scope

- Sums (Q21), and a relation on pairs as an atom.
- Recursion inside a field, and allocation in recursive steps (Q25).
- Negative answers (D43).

## What to report back

In `doc/reports/REPORT-P11.md`: the status of each criterion and theorem; **design findings** against Q24, Q26, Q27, D36, D41 and M1–M10, with evidence (this matters most). In particular: P11.0's list and what each refusal cost; whether universal coverage needed anything beyond the generated families; what told a cut from an absence in the record; where the source theorem and the search theorem had to agree on the valuation; and what a user must still write for a query of this shape. Don't edit `doc/DESIGN.md`; propose changes in the report.
