# Task brief: step K3 (a checked interval closer for the reference solver)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V3-S4-P2.md` §1 ("Certificates and interval closure"), `doc/reports/REPORT-S4.md` (F7), and `doc/DESIGN.md` D14, D40, L3, L19

## Goal and scope

The reference solver enumerates a box and reports an empty interval as unknown. So a run passes an unsatisfiable leaf as exhaustive only when a closer is supplied (`k7_stages` against `k7_stages_noCloser`). REPORT-S4 proposes to close a one-variable empty interval inside the reference solver.

The solver's own bounds can't justify that. `lo` and `hi` are clipped at sentinels that depend on the radius. Run on Lean 4.25.0 at `4cdb4e6`:

```lean
def x5 : List Atom := [.eq ⟨[1], -5⟩]                      -- x = 5
#eval (lo 3 x5 0, hi 3 x5 0, checkModel x5 [5])            -- (5, 4, true)
def contra : List Atom := [.le ⟨[-1], 0⟩, .eq ⟨[1], 1⟩]    -- x ≥ 0 and x + 1 = 0
#eval (lo 3 contra 0, hi 3 contra 0)                       -- (0, -1)
```

Both stores have crossed bounds at radius 3. The first has a model. A closer that trusted the crossing would be unsound; the existing checker would reject its certificate, and the step must keep it that way.

This is a small step. Parts, in stop order:

- **K3.1** The interval closer, as a `closer` for `refSolverC`.
- **K3.2** The two controls, and K7's claims either proved or qualified.

Three tasks run beside this one (`doc/TASK-S5.md`, `doc/TASK-B3.md`, `doc/TASK-P3.md`); none edits the solver.

You may edit `KicsLean/RefSolver.lean`, add a module beside it, edit `Cleap/Tests/EmptyLog.lean`, `doc/reports/REPORT-S4.md` (F7's wording only), and add tests. Don't change `refSolverC`, `checkClose`, `Progress`, `refSolverC_model_le` or the reference schedule's default; the schedule with no closer stays available as a control.

Where the design and this brief disagree, follow this brief and record the disagreement. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| G1 | What closes | Two atoms of the current store that state contradictory unit bounds on one column. The closer returns the combination of those two, by their indices and signs, and nothing else. |
| G2 | Who decides | `checkClose`. Every closure passes through it, so only constraints in the store can justify a certificate. The closer is a proposer; its soundness needs no new theorem beyond the checker's. |
| G3 | Other columns | They don't prevent the local proof. A store with a contradiction on one column and any constraints on others is closed. |
| G4 | Never | Close because `lo` and `hi` cross. Those include the radius's sentinels. |
| G5 | Separation | Enumeration and closing stay two functions. The enumeration's results are unchanged for every store with a model in the box. |
| G6 | Claims | A finite table of rounds proves what it lists. "Every round from stage 2" and "never exhaustive" are universal: prove them for the example, or word the report as a table. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| J1 | For a store with two atoms that bound one column to an empty interval, the closer proposes a combination that `checkClose` accepts, at every radius | Required |
| J2 | For a store with a model, the solver with the interval closer never returns `close`, at any radius (from the checker's soundness) | Required |
| J3 | For `k7` with the interval closer: every round from some stage is exhaustive, and the plain answer is covered; as a theorem over all later stages, or the report's sentence replaced by the table | Required for K3.2 |
| J4 | For `k7` with no closer: no round is exhaustive, as a theorem over all stages, or the sentence qualified | Required for K3.2 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| D1 | `x = 5` at radius 3 | Unknown: the bounds cross, no two atoms contradict, and no closure is proposed that the checker accepts |
| D2 | `x ≥ 0` and `x + 1 = 0` at radius 3 | Closed, by the two atoms |
| D3 | D2 beside unrelated constraints on a second column | Closed |
| D4 | A contradiction that needs three atoms | Unknown with the interval closer; closed with `pairCloser` only if two suffice. Pin what each does |
| D5 | The benchmarks of REPORT-C3b and K2's Y2 with the interval closer | No label changes from witnessed; no row loses soundness |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] K3.1: J1, J2, D1–D4. K3.2: J3, J4, D5.
- [ ] `doc/TRACE.md` gains section 60. `doc/reports/REPORT-K3.md` is added (short).

## Out of scope

- A decision procedure, or closure by more than two atoms.
- Refutation progress as a law (D40).
- Changing which closer the registered schedules use.

## What to report back

In `doc/reports/REPORT-K3.md`: the status of each criterion and theorem, and any **design finding** against D40 and G1–G6. In particular: whether the interval closer should become the reference schedule's default, and what a law of refutation progress would say for it. Don't edit `doc/DESIGN.md`; propose changes in the report.
