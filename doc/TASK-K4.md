# Task brief: step K4 (the interval closer: a local refinement theorem, extrema, and the default)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B3-K3-P3-S5.md` (K3, and item 3 of its order), `doc/reports/REPORT-K3.md` (F1–F5), and `doc/DESIGN.md` D14, D40, L3, L19, L24

## Goal and scope

Step K3 built a checked interval closer. It is to become the reference schedule's default (D40). REPORT-K3 leaves one thing unsettled: whether closing early can cost a witness elsewhere in the same solver invocation, and proposes monotonicity of the driver in its budget to settle it. Astra proposes a simpler and stronger local statement, by reasoning from the definitions:

> At equal radius, depth, allowance and store, the two solver runs return equal remaining credit and identical ordered leaves. The only permitted change at a leaf is from unresolved to closed.

It was tested before this brief, on Lean 4.25.0 at `0b0d0fe`. Over 1,885 stores of up to three atoms on two columns, radii 0 to 3, depths and budgets from 0 to 6 taken independently (188,500 runs), `solveW` with `refSolverC intervalCloser r` and with no closer return the same credit and leaf lists that agree position by position, or differ only by unresolved becoming closed. In 37,760 runs they differ. No exception. This is evidence, not a proof.

Parts, in stop order:

- **K4.1** The local refinement theorem.
- **K4.2** The extremal closer, equal in existence of a checked closure.
- **K4.3** Refutation progress relative to a class.
- **K4.4** The migration of the default.
- **K4.5** (Optional) The symbolic round, as a lemma.

Four tasks run beside this one: `doc/TASK-V4.md` and `doc/TASK-B4.md` (which doesn't change `defaultSchedule`; this step does), `doc/TASK-P4.md`, `doc/TASK-S6.md`.

You may edit `KicsLean/IntervalCloser.lean`, `RefSolver.lean`, add modules beside them, edit `Cleap/Bridge/Statement.lean` (`defaultSchedule` and a named control only), `S5Guard.lean` and `S5Call5.lean` (generalising the route over the closer), `Cleap/Tests/K7Rounds.lean`, and add tests. Don't change `solveW`, `checkClose`, `refSolverC`, `Progress` or `refSolverC_model_le`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| L1 | The theorem | As quoted above, for `solveW` at independent depth `d` and budget `b`: equal second components, and the leaf lists related pointwise by "equal, or unresolved on the left and closed on the right", which keeps order and multiplicity. |
| L2 | Its proof | Three steps. From a successful proposal, extract the two atoms; their common column `k` is below the store's width; relate `upperB` and `lowerB` to `upperOf` and `lowerOf`, both signs of an equality included. For crossing bounds `l > u` the folds give `hi r Γ k ≤ u < l ≤ lo r Γ k` at every radius, the sentinels keeping the inequalities, so the box step answers unknown there. Then induct on the depth, with credit and store general: at a closure both sides spend one call; otherwise they take the same step; at a split, equal credit left by the first child gives equal credit to the second. |
| L3 | Not the converse | A box step that answers unknown doesn't mean a proposal exists: `x = 5` at radius 3 has crossed sentinels and a model. Keep D1 as the control. |
| L4 | Scope | The theorem is about one solver invocation. Pruning earlier in a search can change node use and stopping. Anything about a whole round is a separate statement; state one if the migration needs it, and say what it assumes. |
| L5 | Monotonicity in budget | Not needed for L1 and not proved here for `solveW`, where more depth can let a left subtree use credit the right had. For `solve f`, where depth follows budget, it is a useful later lemma. |
| L6 | Extrema | One fold over the atoms with their indices keeps, per column, the least upper bound and the greatest lower bound with their atoms and signs. Equivalence is of the **existence** of a closure `checkClose` accepts; which pair is returned is free. Account for the fold, the table and the certificate in what a call costs. |
| L7 | Refutation progress | `RefProgress C solver`: for every store in the class `C`, every positive budget closes every leaf. `C` is any predicate; the first instance is "holds two atoms that state crossing unit bounds on one column", closed under adding atoms, with one call at every radius. Refutation of every unsatisfiable store is not claimed; D4 stays as its counterexample. A threshold that depends on the store is allowed in the definition for later backends. |
| L8 | Migration | The reference schedule's closer becomes the interval closer. The schedule with no closer keeps a name of its own as the control. Every registered statement is rechecked at the schedule it names: generalise the route (`covered_of_cmpF`, `coversObs_of_derivation`'s callers) over the closer where the underlying theorem already allows it, then move the default. No record changes its schedule silently. |
| L9 | Three atoms | Contradictions through an alias or a constructor binding (B4, B5 of REPORT-C3b) are out. When unit equalities are propagated later, the derivation is kept in the original atoms for `checkClose`, and L1 is revisited, since such a store may split today. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | A successful proposal makes the box step answer unknown at every radius | Required for K4.1 |
| A2 | **The local refinement** (L1) | Required for K4.1 |
| A3 | Corollary: at equal inputs, the first model leaf and its position are the same with and without the closer; so `refSolverC_model_le`, the staged law and every witness theorem carry over | Required for K4.1 |
| A4 | The extremal closer proposes an accepted closure exactly when the pairwise one does | Required for K4.2 |
| A5 | `RefProgress` for the crossing class, with the extremal closer, at every radius; the class is closed under adding atoms | Required for K4.3 |
| A6 | The route theorems generalised over the closer; each registered coverage statement holds at the schedule it names after the move | Required for K4.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| S1 | The brute-force comparison of this brief, kept as a regression at a size CI can afford | No exception |
| S2 | D1 to D4 of step K3 with the extremal closer | Unchanged |
| S3 | A store of many atoms on one column | The extremal closer reads it once; count the list traversals of both forms and pin them |
| S4 | `#logic_record` for `t6`, `e12`, `call5`, `call6`, `predQ` before and after the move | Each names its schedule; none changes without a line in the report |
| S5 | K7 with the default schedule | Exhaustive at every stage from 2, now at the default; the named control is never exhaustive |
| S6 | The benchmarks of REPORT-C3b at the new default | No witnessed label lost |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] K4.1: A1–A3, S1. K4.2: A4, S2, S3. K4.3: A5.
- [ ] K4.4: A6, S4–S6.
- [ ] `doc/TRACE.md` gains section 64. `doc/reports/REPORT-K4.md` is added.

## Out of scope

- Propagation of unit equalities, and closure by three atoms.
- A decision procedure.
- A general stabilisation theorem for rounds. K4.5 may extract K7's symbolic round as a lemma parameterised by probe, pruning and leaf outcomes; if it does, it states exactly which observation stabilises, and assumes stability of the solver observations it uses. A fixed finite tree alone doesn't give equal rounds: the radius can turn an unresolved leaf into a witness, models can differ, and counters vary.

## What to report back

In `doc/reports/REPORT-K4.md`: the status of each criterion and theorem; **design findings** against D40 and L1–L9, with evidence (this matters most). In particular: whether A2 needed anything about `checkClose` beyond soundness; what a round-level statement would need; the measured cost of a call in both forms; and whether any registered statement couldn't move. Don't edit `doc/DESIGN.md`; propose changes in the report.
